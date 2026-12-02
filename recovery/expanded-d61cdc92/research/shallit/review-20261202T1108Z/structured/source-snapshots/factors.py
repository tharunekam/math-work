from plane import *
import sys
S=('12','23','14','32')
def iterword(word,k):
 for i in range(k): word=''.join(S[int(x)-1] for x in word)
 return word
# closed pair-language computed by closure from letter1
def factors(l):
 h=(l-1).bit_length()
 pairs={'12'}
 while True:
  bigger={z[i:i+2] for t in pairs for z in [iterword(t,1)] for i in range(3)} | pairs
  if bigger==pairs: break
  pairs=bigger
 return {w[i:i+l] for t in pairs for w in [iterword(t,h)] for i in range(len(w)-l+1)}
def optuple(t):
 return tuple(next(j for j in range(i+1) if t[j]==v) for i,v in enumerate(t))
def allowedwords(c,f):
 a,b,d,e=c
 from collections import defaultdict
 D=defaultdict(list)
 W=[(w,bytes(int(s) for s in w)) for w in f]
 # convert to single int base 256 with bias, packed arithmetic no carry issues for these signs
 abmin=3*(min(a,0)+min(b,0)) 
 demin=3*(min(-d,0)+min(-e,0))
 off=-min(abmin,demin)
 # to compare a*w1+b*w2=-d*w3-e*w4, both shifts same
 packed=[int.from_bytes(bytes(s-1 for s in u),'big') for w,u in W]
 bias=off*int.from_bytes(b'\x01'*len(W[0][0]),'big')
 for j,y in enumerate(packed):
  for i,x in enumerate(packed):
   D[bias+a*x+b*y].append((i,j))
 for j,w in enumerate(packed):
  for i,z in enumerate(packed):
   key=bias-d*z-e*w
   for x,y in D.get(key,()): yield x,y,i,j
if __name__=='__main__':
 for l in map(int,sys.argv[1:]):
  f=factors(l); print('length',l,len(f),flush=True)
  for c in C:
   pat=collections.Counter(optuple(t) for t in allowedwords(c,f))
   n=sum(pat.values())
   print(c, n,pat.get((0,1,2,3),0),len(pat),flush=True)
