"""Positive-coefficient, interval enclosure of Z, independent of Newton/FFT.

Tail elementary coefficients are bounded by those of exp(tail_mass*z).
Every operation in the certificate uses mpmath interval arithmetic.
"""
import json, math
from pathlib import Path
from fractions import Fraction as F
import mpmath as mp
mp.mp.dps=80;mp.iv.dps=75
iv=mp.iv
def Q(q):
    q=F(q);return iv.mpf(q.numerator)/q.denominator
def bounds(x):return [str(mp.mpf(x.a)),str(mp.mpf(x.b))]
def ub(x):return mp.mpf(x.b)
def lb(x):return mp.mpf(x.a)
def cc(m):return F(math.comb(2*m,m),4**m)
N=4096;K=30
H=[F(0)];S=[F(1)]
for r in range(1,N+2):H.append(H[-1]+F(1,r))
for m in range(1,N//2+2):S.append(S[-1]+(1-cc(m))/F(2*m*(2*m-1)))
def mu(r):
    if r==1:return F(0)
    if r==2:return F(1)
    if r%2:return S[(r-1)//2]
    m=r//2;return S[m]-cc(m)/(4*m)
def E(r):
    return 2*iv.log(2)-1-iv.euler if r==1 else Q(H[r-1])+2*iv.log(2)-Q(mu(r))-iv.log(r)-iv.euler
negative=iv.mpf(0)
maxabs=mp.mpf(0)
maxrank=0
for r in range(1,N+1):
    er=E(r)
    if ub(er)<0:negative-=er
    else:assert lb(er)>0
    if r>=3:
        rr=max(abs(lb(er)),abs(ub(er)))
        if rr>maxabs:maxabs=rr;maxrank=r
# For odd r=2m+1, E=H_m-ln(m+1/2)-gamma - tail_c(m),
# with the first term positive and tail_c(m)<1/(6 sqrt(pi) m^(3/2)).
# r>N means m>=N/2; bound the series by its first term plus an integral.
m=N//2
tailneg=(Q(F(1,m))**Q(F(3,2))+2/iv.sqrt(m))/(6*iv.sqrt(iv.pi))
neg=negative+tailneg
assert ub(neg)<mp.mpf('.347') and maxabs<mp.mpf('.04')
# For remaining odd r, E<=1/(8m^2), using H_m-ln m-gamma<1/(2m)
# and ln(1+x)>=x-x^2/2. The opposite bound is -tail_c(m).
# For remaining even r, 0<E<c_m/(4m). These explicit bounds also
# establish the variance-comparison hypothesis beyond the finite head.
odd_abs=max(ub(Q(F(1,8*m*m))),ub(1/(6*iv.sqrt(iv.pi)*Q(m)**Q(F(3,2)))))
even_abs=ub(1/(4*iv.sqrt(iv.pi)*Q(m)**Q(F(3,2))))
assert max(odd_abs,even_abs)<maxabs and maxrank==3
# Even r=2m: E=H_m-ln m-gamma-1/(2m)+c_m/(4m)-tail_c(m).
# E> c_m/(4m)-1/(12m^2)-1/(6 sqrt(pi)m^(3/2)).
# c_m>1/sqrt(pi(m+1/2)); the expression is positive for m>=12.
# The finitely many even r<=22 have been enclosed above.
assert 3*mp.sqrt(mp.mpf(12)/mp.mpf('12.5'))>2+mp.sqrt(mp.pi/12)
rows=[]
for frac in [F(371,250),F(3,2)]:
    p=Q(frac);L=(iv.pi/(p*iv.sin(iv.pi/p)))**p
    C=iv.exp(-p*(1+iv.euler))
    eps=1/(6*iv.sqrt(iv.pi)*Q(m)**Q(F(3,2)))
    # Head exact full-slack weights.
    e=[iv.mpf(1)]+[iv.mpf(0) for _ in range(K)]
    for r in range(1,N+1):
        w=iv.exp(-p*(2*iv.log(2) if r==1 else Q(H[r-1])+1+2*iv.log(2)-Q(mu(r))))
        for k in range(min(K,r),0,-1):e[k]+=w*e[k-1]
    # Each omitted w_r<=C exp(p eps)r^-p; integral upper bound.
    T=C*iv.exp(p*eps)*Q(N)**(1-p)/(p-1)
    t=[iv.mpf(1)]
    for j in range(1,K+1):t.append(t[-1]*T/j)
    aa=[]
    for k in range(1,K+1):
        ek=sum((e[k-j]*t[j] for j in range(k+1)),iv.mpf(0))
        aa.append(iv.exp(p*(k*Q(H[k])-1))*ek/L**k)
    prefix=sum(aa,iv.mpf(0))
    # Cauchy/Jensen and product Bernoulli variance bound for k>=31.
    # V>=exp(-.04p)(k/p-1)>=b*k, b=exp(-.04p)(1/p-1/31).
    pref=iv.sqrt(L)*iv.exp(-p*(1+iv.log(2)/2-neg))
    b=iv.exp(-p*Q(F(1,25)))*(1/p-Q(F(1,31)))
    vmin=b*31
    # sqrt(k)exp(-3*b*k/2) decreases on [31,infty).
    rig=pref*((1+1/(8*vmin)+5/(24*vmin**2))/iv.sqrt(2*iv.pi*b)+iv.sqrt(31)/3*iv.exp(-3*vmin/2))
    s=(1+p)/2
    # Convex midpoint integral upper bound for sum k^-s, k>=31.
    ztail=Q(F(61,2))**(1-s)/(s-1)
    tail=rig*ztail;total=prefix+tail
    assert ub(total)<1
    # Retain some positive E terms to check the subsidiary Z_{>=2}<.61.
    # log((1+exp(-pE)y)/(1+y))<=-(1-exp(-pE))*y/(1+y) for E>0.
    credit=iv.mpf(0)
    for r in range(2,31,2):
        er=E(r);assert lb(er)>0
        y=(Q(31)/r)**p/L
        credit+=(1-iv.exp(-p*er))*y/(1+y)
    improved=prefix+tail*iv.exp(-credit)
    nonsingle=improved-e[1]/L
    assert ub(nonsingle)<mp.mpf('.61')
    # a1 enters width-w normalizers.
    width=iv.exp((aa[0]+total)/2)-1
    rows.append({'p':str(frac),'L':bounds(L),'negative_E_sum_upper':bounds(neg),'tail_weight_mass_upper':bounds(T),'a1_upper':bounds(aa[0]),'a1_to_a30_upper':bounds(prefix),'C_rig_upper':bounds(rig),'tail_Z_upper':bounds(tail),'Z_upper':bounds(total),'width_normalizer_upper':bounds(width),'positive_E_credit':bounds(credit),'Z_with_positive_credit_upper':bounds(improved),'Z_nonsingleton_upper':bounds(nonsingle),'a_k_upper':[bounds(a) for a in aa]})
out={'method':'75 decimal digit interval arithmetic; positive coefficient recursion; exponential tail domination; integral series tail','N':N,'K':K,'max_abs_E_finite_r_ge3':str(maxabs),'rows':rows}
(Path(__file__).parent/'normalizer.json').write_text(json.dumps(out,indent=2)+'\n')
for row in rows:print(json.dumps({k:v for k,v in row.items() if k!='a_k_upper'},indent=2))
