import json, math
from pathlib import Path
from fractions import Fraction as F
import mpmath as mp
import sympy as sy
mp.mp.dps=55
c=lambda m:F(math.comb(2*m,m),4**m)
H=lambda m:sum((F(1,k) for k in range(1,m+1)),F(0))
S=lambda m:1+sum(((1-c(k))/F(2*k*(2*k-1)) for k in range(1,m+1)),F(0))
def mu(r):return 0 if r==1 else 1 if r==2 else S((r-1)//2) if r%2 else S(r//2)-c(r//2)/(2*r)
T=sy.symbols('T');tested=0
for mask in range(1,1<<10):
    ss=[i+1 for i in range(10) if (mask>>i)&1];k=len(ss)
    cost=sum((T if r==1 else H(r-1)+1+T-mu(r) for r in ss),0)-(k*H(k)-1)
    boosted=sum((T if r==1 else H(r-1)-H(j)+(j==0)+T-mu(r) for j,r in enumerate(ss)),0)
    assert sy.expand(cost-boosted)==0;tested+=1
leg=[]
for r in [1,2,3,4,5,10,20,101]:
    for t in [mp.mpf('.01'),mp.mpf('.5'),mp.mpf(3),mp.mpf(20)]:
        u=t/r;M=r-1
        g=2/mp.pi*mp.quad(lambda ph:(mp.cos(ph)**2+mp.exp(-2*u)*mp.sin(ph)**2)**(mp.mpf(M)/2),[0,mp.pi/2])
        lhs=mp.exp(-u)*g;P=mp.legenp(mp.mpf(M)/2,0,mp.cosh(u));middle=mp.exp(-t/(2*r))*mp.exp(-t/2)*mp.besseli(0,t/2)
        assert abs(lhs-mp.exp(-u/2-t/2)*P)<mp.mpf('1e-48')
        assert lhs<=middle+mp.mpf('1e-48')
        leg.append({'r':r,'t':str(t),'lhs':str(lhs),'rhs':str(middle)})
androws=[]
for k in [2,3,4,6,10,20,50,100,1000]:
    W=mp.mpf(2)**(2-2*k)*(2**k-k-1);J=mp.mpf(2)**(2-2*k)*k*(2**(k-1)-1)
    ratio=W*mp.log(1/W,2)/J;assert ratio<2
    androws.append({'k':k,'small_mass_ratio':str(ratio)})
# M=3 middle slice: exact spectrum squared divided by alpha.
M=3;A=[x for x in range(8) if bin(x).count('1')==1];ex=F(0)
for t in range(8):
    a=sum((-1)**bin(t&x).count('1') for x in A)
    nu=F(a*a,8*len(A));ex+=nu*(H(3)-H(bin(t).count('1'))+(t==0))
assert ex==F(29,24)
out={'weight_identity_subsets_checked':tested,'Mehler_cases':leg,'AND_sharpness':androws,'M3_middle_slice_boosted_exact':str(ex),'M3_claimed_mu4':str(S(2)-c(2)/8)}
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n');print('passed',tested,'weight identities,',len(leg),'Mehler identities, and sharpness checks')
