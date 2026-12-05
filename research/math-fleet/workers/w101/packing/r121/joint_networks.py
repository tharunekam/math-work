"""Find exact complete prefixes by re-solving several cut-line networks jointly."""
import argparse
import ctypes
import json
import re
from math import ceil, floor, isqrt
from itertools import permutations
from urllib.request import urlopen
from hashlib import sha256
import numpy as np
from scipy.linalg import qr

def prepare(geometry):
    xs=sorted({v for _,x,y,w,h in geometry for v in (x,x+w)})
    ys=sorted({v for _,x,y,w,h in geometry for v in (y,y+h)})
    nx,ny=len(xs)-2,len(ys)-2
    m=len(geometry);d=nx+ny
    # Width-height and width+height as linear forms on interior cuts and side.
    diff=np.zeros((m,d+1));total=np.zeros((m,d+1));ribs=[]
    def unit(i,length,offset):
        out=np.zeros(d+1)
        if i==length-1:out[-1]=1
        elif i:out[offset+i-1]=1
        return out
    for i,(_,x,y,w,h) in enumerate(geometry):
        l,r=xs.index(x),xs.index(x+w);b,t=ys.index(y),ys.index(y+h)
        ribs.append((l,r,b,t))
        W=unit(r,len(xs),0)-unit(l,len(xs),0)
        H=unit(t,len(ys),nx)-unit(b,len(ys),nx)
        diff[i]=W-H;total[i]=W+H
    basis=qr(diff[:,:d].T,pivoting=True,mode='economic')[2][:d]
    if np.linalg.matrix_rank(diff[basis,:d])!=d:return None
    inv=np.linalg.inv(diff[basis,:d])
    M=total[:,:d]@inv/2
    slopes=total[:,-1]/2-M@diff[basis,-1]
    slack=np.abs(M).sum(axis=1)
    return (ribs,nx,ny,slopes,slack)

def ranges(topology,side,n):
    _,_,_,slopes,slack=topology
    mid=side*slopes-.5
    # Clamp the rounded bounds outward. They are screening constraints only:
    # candidate placements pass integer verification independently.
    lows=np.maximum(1,np.ceil(mid-slack-1e-6)).astype(int)
    highs=np.minimum(n,np.floor(mid+slack+1e-6)).astype(int)
    return list(zip(map(int,lows),map(int,highs)))

def interval_match(bounds,n,labels=None):
    # Earliest-deadline matching of sorted interval domains to consecutive labels.
    from heapq import heappush,heappop
    seq=sorted(bounds);pos=0;active=[]
    labels=list(range(1,n+1)) if labels is None else sorted(labels)
    for k in labels:
        while pos<len(seq) and seq[pos][0]<=k:
            heappush(active,seq[pos][1]);pos+=1
        if not active or heappop(active)<k:return False
    return pos==len(bounds)==len(labels)

def formulate(boards,n,ms,labels,free_cuts=False):
    expr=[f'(set-option :timeout {ms})','(set-logic QF_LIA)']
    names=[];all_k=[];coords=[]
    def integer(nm):
        expr.append(f'(declare-const {nm} Int)');names.append(nm);return nm
    for j,(topology,s) in enumerate(boards):
        ribs,nx,ny,_,_=topology
        X=['0',*(integer(f'x{j}_{q}') for q in range(nx)),str(s)]
        Y=['0',*(integer(f'y{j}_{q}') for q in range(ny)),str(s)]
        for axis in [X,Y]:
            if free_cuts:
                for z in axis[1:-1]:expr.append(f'(assert (and (<= 0 {z}) (<= {z} {s})))')
            else:
                for l,r in zip(axis,axis[1:]):expr.append(f'(assert (< {l} {r}))')
        if free_cuts:
            for u,(l,r,b,t) in enumerate(ribs):
                for L,R,B,T in ribs[:u]:
                    expr.append(f'(assert (or (<= {X[r]} {X[L]}) (<= {X[R]} {X[l]}) (<= {Y[t]} {Y[B]}) (<= {Y[T]} {Y[b]})))')
        coords.append((s,ribs,X,Y))
        for i,((l,r,b,t),(lo,hi)) in enumerate(zip(ribs,ranges(topology,s,n))):
            k=integer(f'k{j}_{i}');all_k.append(k)
            w=f'(- {X[r]} {X[l]})';h=f'(- {Y[t]} {Y[b]})'
            expr.append(f'(assert (and (<= {lo} {k}) (<= {k} {hi})))')
            expr.append(f'(assert (= (+ {w} {h}) (+ (* 2 {k}) 1)))')
            expr.append(f'(assert (or (= {w} {k}) (= {h} {k})))')
    domains=[]
    for topology,s in boards:domains.extend(ranges(topology,s,n))
    viable=[]
    for i,(lo,hi) in enumerate(domains):
        rest=domains[:i]+domains[i+1:]
        allowed=[k for k in labels if lo<=k<=hi and interval_match(rest,n,[j for j in labels if j!=k])]
        if not allowed:
            expr.append('(assert false)');return expr,names,coords
        viable.append(allowed)
        choices=' '.join(f'(= {all_k[i]} {k})' for k in allowed)
        expr.append('(assert (or '+choices+'))')
    for k in labels:
        choices=' '.join(f'(= {all_k[i]} {k})' for i,opts in enumerate(viable) if k in opts)
        expr.append('(assert (or '+choices+'))')
    offset=0
    for topology,s in boards:
        terms=[]
        for i in range(offset,offset+len(topology[0])):
            for k in viable[i]:terms.append(f'(ite (= {all_k[i]} {k}) {k*(k+1)} 0)')
        expr.append('(assert (= (+ '+' '.join(terms)+f') {s*s}))')
        offset+=len(topology[0])
    expr.append('(assert (distinct '+' '.join(all_k)+'))')
    for k in set(range(1,n+1))-set(labels):
        for name in all_k:expr.append(f'(assert (not (= {name} {k})))')
    expr.append('(assert (= (+ '+' '.join(all_k)+f') {sum(labels)}))')
    return expr,names,coords

def check_boards(boards,n,ms,labels=None,free_cuts=False):
    from balance import check_box
    # Call libz3 in two phases to avoid querying a model after unknown/unsat.
    lib=ctypes.CDLL('libz3.so.4')
    lib.Z3_mk_config.restype=ctypes.c_void_p
    lib.Z3_mk_context.argtypes=[ctypes.c_void_p];lib.Z3_mk_context.restype=ctypes.c_void_p
    lib.Z3_del_config.argtypes=[ctypes.c_void_p];lib.Z3_del_context.argtypes=[ctypes.c_void_p]
    lib.Z3_eval_smtlib2_string.argtypes=[ctypes.c_void_p,ctypes.c_char_p];lib.Z3_eval_smtlib2_string.restype=ctypes.c_char_p
    cfg=lib.Z3_mk_config();ctx=lib.Z3_mk_context(cfg);lib.Z3_del_config(cfg)
    labels=list(range(1,n+1)) if labels is None else sorted(labels)
    expr,names,coords=formulate(boards,n,ms,labels,free_cuts)
    def evaluate(q):return lib.Z3_eval_smtlib2_string(ctx,q.encode()).decode().strip()
    try:
        status=evaluate('\n'.join(expr+['(check-sat)']))
        if status!='sat':return status,None
        values=dict((k,int(v)) for k,v in re.findall(r'\((\w+) (\d+)\)',evaluate('(get-value ('+' '.join(names)+'))')))
    finally:lib.Z3_del_context(ctx)
    def get(s):return int(s) if s.isdigit() else values[s]
    out=[]
    for j,(s,ribs,X,Y) in enumerate(coords):
        g=[(values[f'k{j}_{i}'],get(X[l]),get(Y[b]),get(X[r])-get(X[l]),get(Y[t])-get(Y[b])) for i,(l,r,b,t) in enumerate(ribs)]
        check_box(s,s,g);out.append((s,g))
    assert sorted(p[0] for _,g in out for p in g)==labels
    return status,out

def pair_sides(n):
    area=n*(n+1)*(n+2)//3
    for s in range(16,isqrt(area//2)+1,2):
        t=isqrt(area-s*s)
        if t*t+s*s==area and t%2==0:
            yield from sorted({(s,t),(t,s)})

if __name__=='__main__':
    from collections import Counter
    from pathlib import Path
    from bouwkamp import CODES,DIGEST,decode
    opts=argparse.ArgumentParser()
    opts.add_argument('--milliseconds',type=int,default=5000)
    opts.add_argument('--max-models',type=int,default=300)
    args=opts.parse_args()
    raw=urlopen(CODES).read();assert sha256(raw).hexdigest()==DIGEST
    prefixes=json.loads(Path(__file__).with_name('prefix-dissection-data.json').read_text())['prefixes']
    P=prepare(next(rec['tiles'] for rec in prefixes if rec['n']==34))
    counts=Counter()
    for lineno,line in enumerate(raw.decode().splitlines(),1):
        order=int(line.split(',')[0].split()[1])
        if order not in (14,16):continue
        _,_,_,g=decode(line)
        T=prepare(g)
        if T is None:continue
        n=34+order
        for s,t in pair_sides(n):
            counts['checked']+=1
            if not interval_match(ranges(P,s,n)+ranges(T,t,n),n):continue
            counts['matching']+=1
            if counts['matching']>args.max_models:continue
            status,witness=check_boards([(P,s),(T,t)],n,args.milliseconds)
            counts[status]+=1
            print(json.dumps({'line':lineno,'n':n,'sides':[s,t],'status':status}),flush=True)
            if witness:print(json.dumps({'n':n,'squares':witness}),flush=True)
    print(json.dumps(counts),flush=True)
