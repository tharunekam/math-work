"""Exact degree-bounded interpolation of the dyadic trace resultant over GF(256)."""
import json,sys
from pathlib import Path

q=256
exp=[];logs={};z=1
for i in range(255):
    assert z not in logs;logs[z]=i;exp.append(z);z<<=1
    if z&q:z^=0x11d
assert z==1
exp*=3
mul=[[0 if not(x and y) else exp[logs[x]+logs[y]] for y in range(256)] for x in range(256)]
inv=[0]+[exp[255-logs[i]] for i in range(1,256)]
def power(x,n):return exp[logs[x]*n%255] if x else int(n==0)
def trim(f):
    while f and not f[-1]:f.pop()
    return f

def resultant(f,g):
    result=1
    while len(g)>1:
        d=len(f)-1;lead=g[-1];n=len(g)-1;remainder=f[:]
        while len(remainder)>=len(g):
            k=len(remainder)-len(g);factor=mul[remainder[-1]][inv[lead]]
            for i,c in enumerate(g):remainder[i+k]^=mul[factor][c]
            trim(remainder)
        if not remainder:return 0
        result=mul[result][power(lead,d-len(remainder)+1)]
        f,g=g,remainder
    return mul[result][power(g[0],len(f)-1)]

def interpolate(xs,ys):
    # Newton divided differences, followed by expansion in the monomial basis.
    data=ys[:]
    for d in range(1,len(xs)):
        for j in range(len(xs)-1,d-1,-1):data[j]=mul[data[j]^data[j-1]][inv[xs[j]^xs[j-d]]]
    poly=[data[-1]]
    for j in reversed(range(len(xs)-1)):
        new=[0]+poly
        for k,c in enumerate(poly):new[k]^=mul[c][xs[j]]
        new[0]^=data[j];poly=new
    return poly

def compute(s):
    a=s-1;h=a+2
    E=[0,2]
    for _ in range(2,h+1):E.append((E[-1]^E[-2])<<1)
    # f has T-degree at most a. The conjugate translation z->z+T²+T
    # leaves the other polynomial with T-degree <=2h. Sylvester row degrees
    # give deg_T Res <= h(a+2h) and deg_b Res <=2h. In b²+b the latter is h.
    Tbound=h*(a+2*h);assert Tbound<256
    ts=list(range(Tbound+1));bs=[];ws=[]
    for b in range(2,256):
        w=mul[b][b]^b
        if w not in ws:ws.append(w);bs.append(b)
        if len(ws)==h+1:break
    by_t=[]
    for t in ts:
        phi=mul[t][t]^t
        powers=[power(phi,i) for i in range(h+1)]
        f=[0]*(h+1)
        for i in range(a+1):
            if i&~a:continue
            for j in range(i+3):
                if E[i+2]>>j&1:f[h-j]^=power(t,i)
        values=[]
        for b in bs:
            f[h]=b^1;g=[0]*(h+1)
            for i,c in enumerate(f):
                for j in range(i+1):
                    if j&~i==0:g[j]^=mul[c][powers[i-j]]
            f[h]=b
            values.append(resultant(f,g))
        by_t.append(interpolate(ws,values))
    coeffs={}
    for wdegree,col in enumerate(zip(*by_t)):
        for j,c in enumerate(interpolate(ts,list(col))):
            assert c in (0,1)
            if c:coeffs.setdefault(j,[]).append(wdegree)
    shift=min(coeffs)
    return dict(a=a,slope=s,removed_t_power=shift,degree_in_t=max(coeffs)-shift,nonzero_powers_of_b_squared_plus_b_by_t_degree={str(k-shift):coeffs[k] for k in sorted(coeffs)})

if __name__=='__main__':
    data=compute(int(sys.argv[1]));print(json.dumps(data))
