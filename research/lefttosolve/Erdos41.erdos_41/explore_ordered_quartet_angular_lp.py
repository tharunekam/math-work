import numpy as np
from scipy.special import beta
from scipy.optimize import linprog
from itertools import combinations_with_replacement
# x<=y<=z<=1 are the four ranks divided by the largest.
levels=np.unique(np.r_[0.,np.arange(.25,4.01,.25),np.arange(4.5,12.1,.5),14,18,24])
S=[]
for i,j,k in combinations_with_replacement(levels,3):
    x,y,z=np.exp([-k,-j,-i])
    if 1-z>2*y+1e-12: continue
    S.append((x,y,z))
x,y,z=np.asarray(S).T
R=1/x+1/y+1/z+1
# t=sin²(theta) computes both physical test integrals without endpoint singularities.
th=(np.arange(10000)+.5)*np.pi/(2*10000)
t=np.sin(th)**2
ws=2*np.cos(th)/np.sqrt(1+t**3)*np.pi/(2*10000)
wd=2/np.sqrt(1+t+t**2)*np.pi/(2*10000)
def fun(spec,t):
    cat,*p=spec
    if cat=='rms': return np.sqrt(1-p[0]+p[0]*t)
    if cat=='pow': return t**p[0]
    if cat=='increment': return np.maximum(0,1-t**p[0])**p[1]
    if cat=='tail': return (1-t)**p[0]
    if cat=='bump':
        v=-np.log(t)
        return np.exp(-abs(v-p[0])/p[1])
    if cat=='baseline': return np.sqrt(np.maximum(.0001,1+p[0]*(t-.5)))
    if cat=='knots':
        return np.interp(np.minimum(-np.log(t),8),np.linspace(0,8,len(p)),p)
    raise ValueError(cat)
specs=[('rms',a) for a in np.linspace(0,1,13)]+[('pow',a) for a in [.1,.25,.5,1,2,4,8]]+[('tail',a) for a in [.125,.25,.5,1,2,4]]+[('bump',i,r) for i in [0,.5,1,2,3,4,6,8] for r in [.4,1,2,4]]
rng=np.random.default_rng(829)
for _ in range(70):
    p=rng.uniform(.06,1.2,5)
    specs.append(('knots',*p))
A=[];b=[];names=[]
for family in ('sum','difference'):
    for s in specs:
        if family=='sum':
            c=8*fun(s,x)*fun(s,y/z)/np.sqrt(x*y)/R
            b.append((2*np.dot(ws,fun(s,t)))**2/3)
        else:
            c=2*(fun(s,x/y)*fun(s,z)/np.sqrt(x*z)+fun(s,x/z)*fun(s,y)/np.sqrt(x*y))/R
            b.append(np.dot(wd,fun(s,t))**2/3)
        A.append(c)
        names.append((family,s))
A=np.asarray(A).T;b=np.array(b)
out=linprog(-b,A_ub=A,b_ub=np.ones(len(x)),bounds=(0,None),method='highs')
if not out.success: raise ValueError(out.message)
print('shapes',len(x),'columns',len(b),'finite-relaxed coefficient',-out.fun,flush=True)
for k in np.flatnonzero(out.x>1e-6): print(out.x[k],names[k],flush=True)
