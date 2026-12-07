"""Verify one full-dimensional mixed hull against the original integer C298 vertex and graph tables."""
from fractions import Fraction as F
from pathlib import Path
import gzip
import json
import sys
import numpy as np

source, certs, bridge = map(Path,sys.argv[1:])
original = json.loads((source / 'original.json').read_bytes())
raw = json.loads(gzip.decompress((certs / 'pole-298-final49-equality.json.gz').read_bytes()))
moment = json.loads((certs / 'pole-298-rank14-moment.json').read_bytes())
packet = json.loads(gzip.decompress(bridge.read_bytes()))
v = np.asarray(original['V'],dtype=np.int64)
g = np.array([[mask >> j & 1 for j in range(16)] for mask in original['G']],dtype=np.int64)
Q = moment['rays']
ext = packet['rays']
assert Q == raw['root']['rays'] and len(ext) == len(set(ext)) and not set(ext).intersection(Q)
assert all(type(i) is int and 0 <= i < len(v) for i in ext)
assert np.max(v) <= 400 and all(all(type(t) is int for t in h) for h in packet['halves'])
w = v[ext]
W = w.sum(axis=1)
z = np.asarray(packet['halves'],dtype=np.int64)
assert z.shape == w.shape and np.all(z>=0) and np.all(z<=2*w) and np.array_equal(z.sum(axis=1),W)
M = v[Q].sum(axis=1)
D = len(raw['root']['policies'])*moment['denominator']
qsum = np.zeros((len(Q),16),dtype=np.int64)
for base, alternatives in zip(raw['root']['policies'],moment['conditional'],strict=True):
    for count, rows in alternatives:
        b = np.array(base)
        b[[Q.index(i) for i in moment['original']]] = rows
        assert b.shape == v[Q].shape and np.all(b>=0) and np.all(b<=2*v[Q]) and np.array_equal(b.sum(axis=1),M)
        qsum += count*b
assert np.array_equal(qsum.sum(axis=1),D*M)
assert 29*D*int(W.max())*int(M.max()) < 2**62 and 29*int(W.max())**2 < 2**62
adj = z@g
crossQ = 4*D*W[:,None]*M-25*adj@qsum.T
assert np.all(crossQ >= 0)
diag = 4*W**2-25*np.einsum('ij,ij->i',z,adj)
assert np.all(diag > 0)
pairs = 0
for start in range(0,len(ext),64):
    end = min(start+64,len(ext))
    r = 4*W[start:end,None]*W[:end]-25*z[start:end]@adj[:end].T
    assert np.all(r >= 0)
    pairs += sum(i+1 for i in range(start,end))
assert pairs == len(ext)*(len(ext)+1)//2
# A modular rank sixteen minor certifies real full dimension.
mat = v[Q+ext].copy()%1009
rank = 0
for col in range(16):
    valid = np.flatnonzero(mat[rank:,col])
    if not len(valid):continue
    i = rank+int(valid[0])
    mat[[rank,i]] = mat[[i,rank]]
    pivot = mat[rank]*pow(int(mat[rank,col]),-1,1009)%1009
    mat[rank+1:] = (mat[rank+1:] - mat[rank+1:,col,None]*pivot)%1009
    rank += 1
assert rank == 16
ind = w[:,[9,11,13,14]].sum(axis=1)
guards = [2*W-5*ind,ind-w[:,[6,7,9,11,14]].sum(axis=1),ind-w[:,[6,7,8,12,15]].sum(axis=1)]
coeffs = []
for h,(a,scale) in enumerate(zip(guards,[5,1,1])):
    assert np.all(a>=0)
    ratios = [F(200*int(x)**2,scale**2*int(y)) for x,y in zip(a,diag,strict=True)]
    coeffs.append((F(80) if h == 0 else F(0)) + sum(sorted(ratios,reverse=True)[:16]))
# The following scalar inequalities include the possible loss from transporting an extremizer.
e,b,r,s = F(1,40000),F(1,175),F(1,10),F(1,5)
den = int(max(coeffs)) + 1
gamma = 2*e**2/den
assert all(c <= den for c in coeffs) and gamma/2 <= e**2
assert (s-9*e)*(r+2*e)+e/2 < F(1,50)-e**2 and s-10*e > r+2*e
assert 2*e+10*e**2 < 3*e and 4*e+10*e**2 < 5*e
xt=(s+2*e)/r*((r+2*e)*(s+e)-F(1,50)+e**2)
xh=2*((r+e)*(s+e)-F(1,50)+e**2)
m=F(53,10)
assert (xt+xh/20)/(s-5*e) < m*e
assert (r+2*e)*(s+e)-b*b < F(1,50)-e**2 and 20*m*e < b < r
assert (r+2*e)*(s+3*e+m*e)-b*b < F(1,50)-e**2
low = min(s-5*e-3*b,s-6*e-3*b,s-2*e,s-3*e-2*b,s-6*b)
assert low == F(29,175) and low-gamma > F(19,115)
result = dict(rank=rank,root_generators=len(Q),added_generators=len(ext),total_generators=len(Q)+len(ext),
              internal_root_positions=len(Q)*(len(Q)+1)//2,original_mixed_positions=int(crossQ.size),
              original_extension_positions=pairs,minimum_extension_diagonal=str(min(F(int(d),200*int(mass)**2) for d,mass in zip(diag,W))),
              exact_guard_denominators=list(map(str,coeffs)),rounded_common_denominator=den,physical_ambient_TV=str(gamma))
print(json.dumps(result,indent=2))
