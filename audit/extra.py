import json, math, sys
from pathlib import Path
import numpy as np
from scipy.special import i0e
from scipy.integrate import quad
from scipy.optimize import brentq, minimize_scalar
import mpmath as mp
from check import metrics,fwht,entropy
OUT=Path(__file__).parent;mp.mp.dps=65
R={}
def mixing(m):
    if m==1:return 2*math.log(2)
    t=brentq(lambda t:m*i0e(t/2)-1,0,10*m*m)
    integral=quad(lambda u:2*i0e(1/(2*u*u))/u if u else 2/math.sqrt(math.pi),0,1/math.sqrt(t),epsabs=2e-13,epsrel=2e-13)[0]
    return math.log(t)+float(mp.euler)+m*integral-2*math.log(m)
def exact_kernel(m):
    f=lambda t:mp.exp(-t/2)*mp.besseli(0,t/2)
    t=mp.findroot(lambda t:m*f(t)-1,1.5)
    val=mp.log(t)+mp.euler+m*mp.quad(lambda t:f(t)/t,[t,10,100,mp.inf])-2*mp.log(m)
    return {'m':str(m),'t0':str(t),'value':str(val)}
R['mixing']={'high_precision':[exact_kernel(mp.mpf('1.5')),exact_kernel(mp.mpf(2))],'integer_scan':{str(m):mixing(m) for m in [1,2,3,4,5,10,20,100]},'continuous_max':{}}
res=minimize_scalar(lambda m:-mixing(m),bounds=(1.01,3),method='bounded',options={'xatol':1e-12});R['mixing']['continuous_max']={'m':res.x,'value':-res.fun}
# Closed-form integration of the polynomial Bessel bound for m>=3.
# Integral from T to infinity of m*f(t)/t, plus ln T + gamma -2ln m.
def integer_bound(m):
    T=1.15*m*m/math.pi
    return math.log(T)+float(mp.euler)-2*math.log(m)+m/math.sqrt(math.pi)*(2/math.sqrt(T)+1/(6*T**1.5)+1/(3*T**2.5))+m/3*float(mp.e1(3*T/4))
R['mixing']['m3_closed_form_bound']=integer_bound(3)
# B_* numerical optimum and all replacement constants.
bopt=minimize_scalar(lambda s:-math.sqrt(s)*i0e(s/2),bounds=(.001,15),method='bounded',options={'xatol':1e-13})
B=math.sqrt(2*math.e)*(-bopt.fun);Bc=mp.mpf('1.545964');a=mp.mpf(6)/5;Lm=mp.mpf('1.568956');lev=mp.log(4+mp.e,2)-mp.e/(4+mp.e)/mp.log(2);bal=1-1/(2*mp.log(2));
ordinary=lev+(1+mp.log(6)+a*Lm)/mp.log(2);centered=lev+(1+mp.log(mp.mpf(27)/4)+a*Lm)/mp.log(2)
# The strengthened coefficient comes from the same source proof, rederived
# below after retaining its exact terms (the source rounds them separately).
R['replacement_constants']={'Bopt_s':bopt.x,'Bopt':B,'Bcert':str(Bc),'ordinary':str(ordinary),'centered':str(centered),'balanced_ordinary':str(ordinary-lev+bal),'balanced_centered_formal':str(centered-lev+bal)}
# Exact finite truth-table dynamic programming for depth and corrected average
# cost, using all variable choices, not a particular tree.
depths=[np.array([0,0],int)];costs=[np.array([0.,0.])];rows=[]
for n in range(1,5):
    N=1<<n;C=1<<N;tt=np.arange(C,dtype=np.uint64);d=np.full(C,n,int);cost=np.full(C,float(n));
    for i in range(n):
        coords=[x for x in range(N) if not ((x>>i)&1)]
        lo=np.zeros(C,dtype=np.uint64);hi=np.zeros_like(lo)
        for j,x in enumerate(coords):lo|=((tt>>x)&1)<<j;hi|=((tt>>(x|(1<<i)))&1)<<j
        dd=1+np.maximum(depths[n-1][lo],depths[n-1][hi]);cc=1+.5*(costs[n-1][lo]+costs[n-1][hi])
        bothconstant=(depths[n-1][lo]==0)&(depths[n-1][hi]==0);cc[bothconstant]=0
        d=np.minimum(d,dd);cost=np.minimum(cost,cc)
    d[[0,C-1]]=0;cost[[0,C-1]]=0;depths.append(d);costs.append(cost)
    baddepth=badavg=0;max_hd=0
    for start in range(0,C,2048):
        masks=tt[start:start+2048];f=2*((masks[:,None]>>np.arange(N,dtype=np.uint64))&1).astype(int)-1;A=fwht(f);p=(A/N)**2;H=entropy(p);inf=np.array([p[:,(np.arange(N)&(1<<i))!=0].sum(axis=1) for i in range(n)]).T;D=np.minimum(inf,1-inf).sum(axis=1)
        bd=H>2*np.maximum(d[start:start+len(masks)]-1,0)*D+1e-10;ba=H>2*cost[start:start+len(masks)]+1e-10;baddepth+=int(bd.sum());badavg+=int(ba.sum())
    rows.append({'n':n,'functions':C,'depth_violations':baddepth,'best_corrected_average_cost_violations':badavg})
R['all_coordinate_tree_bounds_n_le4']=rows
# Parity tree tests, including path-dependent/redundant queries and dead leaves.
rng=np.random.default_rng(680320);n=6;N=1<<n;xs=np.arange(N);chars=np.array([[1-2*(bin(a&x).count('1')%2) for x in xs] for a in range(1,N)])
treecases=[]
def tree(depth,active):
    if depth==0 or (depth<5 and rng.random()<.28):return ('leaf',int(rng.choice([-1,1])))
    a=int(rng.integers(1,N));return (a,tree(depth-1,active),tree(depth-1,active))
def evaltree(T):
    f=np.zeros(N);dep=np.zeros(N);pd=np.zeros(N)
    def rec(t,indices,d):
        if t[0]=='leaf':f[indices]=t[1];dep[indices]=d;return
        a,left,right=t;cherry=left[0]=='leaf' and right[0]=='leaf'
        if cherry:pd[indices]=1
        c=chars[a-1,indices];rec(left,indices[c==1],d+1);rec(right,indices[c==-1],d+1)
    rec(T,np.arange(N),0)
    mm=metrics(f);bound=2*(dep.mean()-pd.mean());assert mm['H']<=bound+1e-10
    assert mm['H']<=2*max(int(dep.max())-1,0)*mm['D']+1e-10
    return {'depth':int(dep.max()),'average':float(dep.mean()),'pdict':float(pd.mean()),'H':mm['H'],'D':mm['D'],'bound':float(bound)}
for d in range(1,6):
    for j in range(200):treecases.append(evaltree(tree(d,[])))
R['random_parity_trees']={'cases':len(treecases),'violations':0,'max_average_bound_gap':max(x['H']-x['bound'] for x in treecases)}
# Exact counterexamples, including a nonconstant near-dictator case with the
# negative offset failing at moderate n.
near=[]
for n in range(3,81):
    q=mp.mpf(2)**(-(n-1));P=(1-2*q)**2;w=4*q*(1-q);h=-P*mp.log(P,2)+w*(2*n-4);D=2*n*q
    near.append({'n':n,'H':str(h),'D':str(D),'claimed_offset_UB':str(mp.mpf('4.9103')*D+mp.log(mp.mpf('.720827'),2))})
R['near_dictator_offsets']=near
(OUT/'extra.json').write_text(json.dumps(R,indent=2)+'\n');print(json.dumps({k:v for k,v in R.items() if k!='near_dictator_offsets'},indent=2))
