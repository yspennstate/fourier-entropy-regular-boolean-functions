"""Finite and exact checks: rational identities, constants, exhaustive small cases, antichains, families."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import json, math, hashlib, itertools, time
from pathlib import Path
from fractions import Fraction as F
import numpy as np
import scipy.special as sp
import scipy.optimize as opt
import mpmath as mp
import sympy as sy
mp.mp.dps=65
OUT=Path(__file__).parent
R={}
def save():
    (OUT/'checks.json').write_text(json.dumps(R,indent=2,default=str)+'\n')
def fwht(a):
    a=np.array(a,copy=True); n=a.shape[-1]; h=1
    while h<n:
        b=a.reshape(*a.shape[:-1],-1,2*h); u=b[...,:h].copy();v=b[...,h:].copy()
        b[...,:h]=u+v;b[...,h:]=u-v;h*=2
    return a
def entropy(p):
    p=np.asarray(p); return -np.sum(sp.xlogy(p,p),axis=-1)/math.log(2)
def metrics(f):
    n=(len(f)-1).bit_length();N=1<<n; a=fwht(f);p=(a/N)**2
    pc=np.array([bin(x).count('1') for x in range(N)])
    inf=np.array([p[(np.arange(N)&(1<<i))!=0].sum() for i in range(n)])
    I=float(inf.sum());D=float(np.minimum(inf,1-inf).sum());v=1-p[0];W=p[pc>=2].sum();J=(p*pc*(pc>=2)).sum()
    return dict(H=float(entropy(p)),I=I,D=D,v=float(v),W=float(W),J=float(J),Delta=float(I-v),balanced=bool(a[0]==0),spectrum={str(i):int(a[i]) for i in np.flatnonzero(a)} if n<=6 else {})
def rational_checks():
    c=lambda m:F(math.comb(2*m,m),4**m)
    H=lambda n:sum((F(1,j) for j in range(1,n+1)),F(0))
    S=lambda m:1+sum(((1-c(j))/F(2*j*(2*j-1)) for j in range(1,m+1)),F(0))
    vals=[]
    for m in range(31):
        hn=sum((c(j)*c(m-j)*(H(2*m)-H(2*j)) for j in range(m+1)),F(0))
        assert hn+c(m)==S(m)
        if m:
            prev=sum((c(j)*c(m-1-j)*(H(2*m-2)-H(2*j)) for j in range(m)),F(0))
            assert hn-prev==F(1,2*m*(2*m-1))+c(m)/(2*m)
        for t in range(2*m+1):
            km=sum((-1)**j*math.comb(t,j)*math.comb(2*m-t,m-j) for j in range(max(0,m-(2*m-t)),min(t,m)+1))
            actual=F(math.comb(2*m,t)*km*km,2**(2*m)*math.comb(2*m,m))
            assert actual==(c(t//2)*c(m-t//2) if t%2==0 else 0)
        vals.append({'m':m,'S_exact':str(S(m)),'S':float(S(m))})
    for m in range(1,31):
        for j in range(m):
            lhs=sy.gamma(m-j-sy.Rational(1,2))*sy.gamma(j+sy.Rational(3,2))/(sy.pi*sy.gamma(m+1))
            rhs=sy.Rational(c(m-1-j).numerator,c(m-1-j).denominator)*sy.Rational(c(j+1).numerator,c(j+1).denominator)/sy.binomial(m,j+1)
            assert sy.simplify(lhs-rhs)==0
    x=sy.symbols('x'); poly=(1+x/2+sy.Rational(10,9)*x*x)**2*(1-x)-1
    cert=x*x*(sy.Rational(3,4)-x)*(sy.Rational(53,27)+sy.Rational(65,81)*x+sy.Rational(100,81)*x*x)
    assert sy.expand(poly-cert)==0
    # Odd-M AM-GM integral independently integrated in theta,rho.
    nodes,weights=np.polynomial.legendre.leggauss(220);rho=(nodes+1)/2; rw=weights/2;phi=(nodes+1)*math.pi/4;pw=weights/2
    odd=[]
    for m in range(1,21):
        M=2*m-1;g=np.sum(((np.cos(phi)[None,:]**2+rho[:,None]**2*np.sin(phi)[None,:]**2)**(M/2))*pw,axis=1)
        hn=float(((g-rho**M)/(1-rho))@rw); ub=1 if m==1 else float(S(m)-c(m)/(4*m))
        if m>1: assert hn+float(c(m))<ub+1e-10
        odd.append({'M':M,'integral_plus_c':hn+float(c(m)),'mu':ub})
    R['rational']={'even':vals,'odd':odd,'Wallis_cases':465,'Bessel_certificate':'exact identity confirmed','limit':str(2*mp.log(2))}
    save()
def exhaustive_boolean():
    rows=[]
    for n in range(5):
        N=1<<n;pc=np.array([bin(t).count('1') for t in range(N)]);count=1<<N; maxima={'HD':0,'balanced_HD':0,'small':0,'granularity_ratio':0};bad={'6.9103':0,'balanced4.9103':0,'granularity':0}; smallnonunate=0
        for start in range(0,count,2048):
            masks=np.arange(start,min(start+2048,count),dtype=np.uint64)
            f=2*((masks[:,None]>>np.arange(N,dtype=np.uint64))&1).astype(np.int32)-1;a=fwht(f);p=(a/N)**2;H=entropy(p)
            inf=np.array([p[:,(np.arange(N)&(1<<i))!=0].sum(axis=1) for i in range(n)]).T if n else np.zeros((len(masks),0))
            D=np.minimum(inf,1-inf).sum(axis=1);J=(p*(pc*(pc>=2))).sum(axis=1);W=p[:,pc>=2].sum(axis=1)
            hratio=np.divide(H,D,out=np.zeros_like(H),where=D>0);sr=np.divide(-sp.xlogy(W,W)/math.log(2),J,out=np.zeros_like(J),where=J>0)
            balanced=a[:,0]==0
            # Exact granularity from integer Walsh coefficients.
            g=np.zeros(len(masks),int)
            for j,row in enumerate(a):
                g[j]=max((n-((abs(int(z))&-abs(int(z))).bit_length()-1) for z in row if z),default=0)
            bad['6.9103']+=int(np.sum(H>6.9103*D+1e-11));bad['balanced4.9103']+=int(np.sum(balanced&(H>4.9103*D+1e-11)));bad['granularity']+=int(np.sum(H>2*g*D+1e-11))
            maxima['HD']=max(maxima['HD'],float(hratio.max()));maxima['balanced_HD']=max(maxima['balanced_HD'],float(hratio[balanced].max(initial=0)));maxima['small']=max(maxima['small'],float(sr.max(initial=0)))
            gratio=np.divide(H,2*g*D,out=np.zeros_like(H),where=(2*g*D)>0)
            maxima['granularity_ratio']=max(maxima['granularity_ratio'],float(gratio.max(initial=0)))
            smallnonunate+=int(np.sum(sr>2+1e-11))
        rows.append({'n':n,'count':count,'maxima':maxima,'violations':bad,'small_mass_violations_even_without_unateness':smallnonunate})
    R['all_boolean_n_le4']=rows;save()
def antichains():
    rng=np.random.default_rng(68032); rhos=np.array([0.,1e-5,.01,.05,.1,.2,.35,.5,.65,.8,.9,.95,.99,.99999,1.]);rows=[];old=[0,1]
    quadx,quadw=np.polynomial.legendre.leggauss(240);phi=(quadx+1)*np.pi/4
    for M in range(1,11):
        N=1<<M;pc=np.array([bin(t).count('1') for t in range(N)]);A=[]
        if M<=5:
            monos=[a|(b<<(1<<(M-1))) for a in old for b in old if a&~b==0];old=monos
            for f in monos:
                chain=[x for x in range(N) if (f>>x)&1 and all(not((f>>(x^(1<<i)))&1) for i in range(M) if (x>>i)&1)]
                if chain:A.append(chain)
        else:
            for k in range(M+1): A.append(np.where(pc==k)[0].tolist())
            for _ in range(100):
                ac=[]
                for x in rng.permutation(N):
                    if all((int(x)&y)!=int(x) and (int(x)&y)!=y for y in ac):ac.append(int(x))
                A.append(ac)
            for _ in range(35):
                k=int(rng.integers(0,M+1));A.append([int(x) for x in np.where(pc==k)[0] if rng.random()<.6])
            A=[a for a in A if a]
        arr=np.zeros((len(A),N));
        for j,a in enumerate(A):arr[j,a]=1
        ah=fwht(arr);alpha=arr.mean(axis=1); nu=ah*ah/(N*N*alpha[:,None]); max_noise_excess=-1.;max_lym_excess=-1.;max_rank_excess=-1.
        for rho in rhos:
            g=float(np.sum(quadw/2*(np.cos(phi)**2+rho*rho*np.sin(phi)**2)**(M/2)))
            conditional=fwht(ah*rho**pc)/N
            # Poisson-binomial rank distribution depends on |x|, and covers all x.
            rankmax=[]
            for k in range(M+1):
                pmf=np.array([1.]);
                for j in range(M):
                    p=(1+rho)/2 if j<k else (1-rho)/2
                    pmf=np.convolve(pmf,[1-p,p])
                rankmax.append(pmf.max())
            max_rank_excess=max(max_rank_excess,max(rankmax)-g)
            max_lym_excess=max(max_lym_excess,float((conditional-np.array(rankmax)[pc]).max()))
            max_noise_excess=max(max_noise_excess,float((np.sum(nu*(rho**pc),axis=1)-g).max()))
            assert max_noise_excess<2e-10 and max_lym_excess<2e-10 and max_rank_excess<2e-10
        B=np.array([sum(1/j for j in range(k+1,M+1))+(k==0) for k in range(M+1)])
        m=(M+1)//2;c=math.comb(2*m,m)/4**m;S=1+sum((1-math.comb(2*j,j)/4**j)/(2*j*(2*j-1)) for j in range(1,m+1));ub=S if M%2==0 else 1 if M==1 else S-c/(4*m)
        be=np.sum(nu*B[pc],axis=1); assert max(be)<ub+2e-10
        # Arbitrary signs, including character multiples, preserve antichain support.
        signed=arr*rng.choice([-1.,1.],size=arr.shape);sh=fwht(signed);snu=sh*sh/(N*N*alpha[:,None]);assert max(np.sum(snu*B[pc],axis=1))<ub+2e-10
        rows.append({'M':M,'antichains':len(A),'conditioning_points_each':N,'rho_values':len(rhos),'max_noise_excess':max_noise_excess,'max_weighted_LYM_excess':max_lym_excess,'max_rank_mass_excess':max_rank_excess,'max_boosted':float(max(be)),'boosted_ub':ub})
        print('antichain',M,len(A),flush=True)
    R['antichains']=rows;save()
def constants():
    results=[]
    for p in [mp.mpf('1.484'),mp.mpf('1.5')]:
        L=(mp.pi/(p*mp.sin(mp.pi/p)))**p;C=2+2*p+mp.log(L,2);base=2*p+mp.log(L,2)
        results.append({'p':str(p),'L':str(L),'Creg':str(C),'Cbal_formal':str(base),'FEIplus_J':str(2+2/mp.log(2)+base),'FEIplus_Delta':str(2*(2+2/mp.log(2)+base)),'full_Delta':str(2*(2+2/mp.log(2)+base)+mp.sqrt(2/(1-mp.log(2))))})
    pstar=mp.findroot(lambda p:mp.diff(lambda q:2+2*q+mp.log((mp.pi/(q*mp.sin(mp.pi/q)))**q,2),p),1.484)
    R['constants']={'p_cases':results,'pstar':str(pstar),'Cstar':str(2+2*pstar+mp.log((mp.pi/(pstar*mp.sin(mp.pi/pstar)))**pstar,2)),'lambert':str(mp.log(4+mp.e,2)-mp.e/(4+mp.e)/mp.log(2)),'lambert_bal':str(1-1/(2*mp.log(2))),'kappa':str(mp.sqrt(2/(1-mp.log(2))))}
    save()
def families():
    rng=np.random.default_rng(32068);rows=[]
    for n in range(1,15):
        N=1<<n;x=np.arange(N,dtype=np.uint32);pc=np.array([bin(int(i)).count('1') for i in x]);
        rows.append({'family':'AND','n':n,**metrics(np.where(x==N-1,1,-1))})
        rows.append({'family':'Majority','n':n,**metrics(np.where(2*pc>=n,1,-1))})
        if n%2==0:
            rows.append({'family':'near_dictator_balanced_LTF','n':n,**metrics(np.where((n-2)*(2*(x&1).astype(int)-1)+2*(pc-(x&1))-(n-1)>0,1,-1))})
        if n<=12:
            for _ in range(35):
                w=rng.choice([-1.,1.],n)*10**rng.uniform(-2,2,n);score=sum(w[i]*(2*((x>>i)&1).astype(int)-1) for i in range(n));theta=rng.choice([0.,float(rng.uniform(score.min()-1,score.max()+1))]);rows.append({'family':'random_LTF','n':n,**metrics(np.where(score>=theta,1,-1))})
        for k in range(1,n+1):
            if n%k:continue
            yes=np.zeros(N,bool)
            for j in range(n//k):yes|=((x>>(j*k))&((1<<k)-1))==((1<<k)-1)
            rows.append({'family':f'Tribes_width_{k}','n':n,**metrics(np.where(yes,1,-1))})
    for k in range(1,4):
        n=k+(1<<k);x=np.arange(1<<n,dtype=np.uint32);address=x&((1<<k)-1);val=(x>>(k+address))&1;rows.append({'family':'Address','k':k,'n':n,**metrics(2*val.astype(int)-1)})
    R['families']={'cases':len(rows),'max_HD':max((r['H']/r['D'],r['family'],r['n']) for r in rows if r['D']>0),'max_bal_HD':max((r['H']/r['D'],r['family'],r['n']) for r in rows if r['D']>0 and r['balanced']),'max_small':max((-r['W']*math.log2(r['W'])/r['J'],r['family'],r['n']) for r in rows if r['J']>0 and r['W']>0),'6_9103_violations':[r for r in rows if r['family']!='Address' and r['H']>6.9103*r['D']+1e-10],'4_9103_bal_violations':[r for r in rows if r['family']!='Address' and r['balanced'] and r['H']>4.9103*r['D']+1e-10],'small_violations':[r for r in rows if r['family']!='Address' and r['W'] and -r['W']*math.log2(r['W'])>2*r['J']+1e-10]}
    (OUT/'families.json').write_text(json.dumps(rows,indent=2)+'\n');save()
if __name__=='__main__':
    rational_checks(); constants();exhaustive_boolean();antichains();families();print(json.dumps({k:v for k,v in R.items() if k in ['constants','families']},indent=2))
