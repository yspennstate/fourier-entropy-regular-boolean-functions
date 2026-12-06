"""Interval certificate of the mixing and rank-tail constants.

Uses positive Bessel series with a geometric remainder. Trapezoids bound
the integral above because f(t)/t is completely monotone, hence convex.
"""
import json
from pathlib import Path
from fractions import Fraction as F
import mpmath as mp
mp.mp.dps=60;mp.iv.dps=45;iv=mp.iv
def q(x):
    x=F(x);return iv.mpf(x.numerator)/x.denominator
def bounds(x):return [str(mp.mpf(x.a)),str(mp.mpf(x.b))]
def upper(x):return mp.mpf(x.b)
def lower(x):return mp.mpf(x.a)
def bessel_e(t,order=0):
    # exp(-t/2) I_order(t/2), only order 0 or 1.
    h=iv.mpf(1) if not order else t/4;s=h
    for k in range(1,81):h*=t*t/(16*k*(k+order));s+=h
    ratio=t*t/(16*81*(81+order));remainder=h*ratio/(1-ratio)
    assert upper(ratio)<1
    return iv.exp(-t/2)*(s+iv.mpf([0,upper(remainder)]))
a=F('1.75368409416689');b=F(50);panels=2000;step=(b-a)/panels
total=iv.mpf(0)
for j in range(panels+1):
    t=q(a+j*step);v=bessel_e(t)/t
    total+=v*(q(F(1,2)) if j in [0,panels] else 1)
T=q(b)
tail=2/iv.sqrt(iv.pi)*(2/iv.sqrt(T)+1/(6*T**q(F(3,2)))+1/(3*T**q(F(5,2))))+q(F(2,3))*iv.exp(-3*T/4)/(3*T/4)
mix=iv.log(q(a))+iv.euler-2*iv.log(2)+2*q(step)*total+tail
assert upper(mix)<mp.mpf('1.568956')
# For m>=3 the following bound is a sum of a constant and positive
# decreasing functions m^-2, m^-4, exp(-c*m*m)/m.
m=iv.mpf(3);T=q(F(23,20))*m*m/iv.pi
mix3=iv.log(T)+iv.euler-2*iv.log(m)+m/iv.sqrt(iv.pi)*(2/iv.sqrt(T)+1/(6*T**q(F(3,2)))+1/(3*T**q(F(5,2))))+m/3*iv.exp(-3*T/4)/(3*T/4)
assert upper(mix3)<mp.mpf('1.547274')
# H(s)=1-s+s I1(s/2)/I0(s/2) has H'<0 at each zero, since
# the Bessel Riccati equation gives H'=-1/(2s) at a zero.
# H(0)=1, so there is at most one zero; a bracket proves existence.
lo=q(F('1.57995'));hi=q(F('1.57997'))
def HH(s):return 1-s+s*bessel_e(s,1)/bessel_e(s)
assert lower(HH(lo))>0 and upper(HH(hi))<0
B=iv.sqrt(2*iv.exp(1))*iv.sqrt(hi)*bessel_e(lo)
assert upper(B)<mp.mpf('1.545964')
# A rigorous lower bound at real m=3/2. Bracket its crossing and use a
# right-endpoint lower sum, then f(t)>=erf(sqrt(t))/sqrt(pi*t) in the tail.
tl=q(F('.91402889'));th=F('.91402890');m=q(F(3,2))
assert lower(m*bessel_e(tl))>1 and upper(m*bessel_e(q(th)))<1
step=(F(50)-th)/5000;integ=iv.mpf(0)
for j in range(1,5001):
    t=q(th+j*step);integ+=bessel_e(t)/t
T=iv.mpf(50)
taillo=2/(iv.sqrt(iv.pi*T))*(1-iv.exp(-T)/iv.sqrt(iv.pi*T))
counterlo=iv.log(tl)+iv.euler-2*iv.log(m)+m*(q(step)*integ+taillo)
assert lower(counterlo)>mp.mpf('1.60')
out={'mixing_m2_upper':bounds(mix),'panels':panels,'mixing_m_ge3_upper':bounds(mix3),'real_m_1_5_lower':bounds(counterlo),'B_star_upper':bounds(B),'B_maximizer_bracket':[bounds(lo),bounds(hi)],'H_at_left':bounds(HH(lo)),'H_at_right':bounds(HH(hi))}
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
