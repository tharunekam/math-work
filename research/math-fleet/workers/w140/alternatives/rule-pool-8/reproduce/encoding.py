"""Numeric encoding helpers for the standalone W140 proof."""
from collections import Counter, defaultdict
import collections
import heapq
import itertools
import math
import re

def numeral(n):
    decimal = str(n)
    hexa = hex(n)
    return decimal if len(decimal) <= len(hexa) else hexa


def ar(name, entries):
    return f"def {name} : Array Nat := #[" + ",".join(map(numeral, entries)) + "]"


def grouped(values, chunk):
    for i in range(0, len(values), chunk):
        yield values[i:i + chunk]


def table(name, values, chunk):
    pages = list(grouped(values, chunk))
    lines = [ar(f"{name}{i}", page) for i, page in enumerate(pages)]

    def tree(lo, hi):
        if hi == lo + 1:
            return f"{name}{lo}"
        mid = (lo + hi) // 2
        return f"(if i < {mid * chunk} then {tree(lo, mid)} else {tree(mid, hi)})"

    lines.append(f"def {name}Read (i : Nat) := ({tree(0, len(pages))}).getD (i % {chunk}) 0")
    return lines

def coded(seq):
    gaps=[x-y-1 for x,y in zip(seq,[-1]+seq)]
    best=None
    for k in range(0,10):
        n=sum(k+2*((delta>>k)+1).bit_length()-1 for delta in gaps)
        if best is None or n<best[0]:best=(n,k)
    return best


def codebits(seq,k):
    word=1
    for delta in reversed([x-y-1 for x,y in zip(seq,[-1]+seq)]):
        rem=delta%2**k; top=(delta>>k)+1; z=top.bit_length()-1
        # k literal low bits; z zero bits then 1 then low z significant bits
        nw=2*z+1+k; prefix=rem+((1+2*(top%2**z))<<(k+z))
        word=(word<<nw)|prefix
    return word

def huffman(weights):
 heap=[]; links={};n=itertools.count()
 for leaf,w in weights.items():heapq.heappush(heap,(w,next(n),leaf))
 while len(heap)>1:
  a,i,x=heapq.heappop(heap);b,j,y=heapq.heappop(heap);key=('t',next(n))
  links[x]=key;links[y]=key;heapq.heappush(heap,(a+b,next(n),key))
 d={}
 def depth(x):
  if x not in d:d[x]=1+depth(links[x]) if x in links else 0
  return d[x]
 return {s:depth(s) for s in weights}


def canonical(lengths):
 buckets=collections.defaultdict(list)
 for k,v in lengths.items():buckets[v].append(k)
 found={};nextcode=0
 for depth in range(1,max(buckets)+1):
  nextcode*=2
  for s in sorted(buckets[depth]):
   found[s]=(depth,nextcode);nextcode+=1
 return found,buckets

def paths(rows):
 counts=Counter(j for r in rows for j in r);orig,buckets=canonical(huffman(counts));hists=defaultdict(Counter);seq=[]
 for row in rows:
  stream=[]
  def walk(ps,d):
   if not ps or ps[0][0]==d:return
   left,right=[],[]
   for l,x in ps:(right if (x>>(l-d-1))&1 else left).append((l,x))
   hists[len(ps)][len(left)]+=1;stream.append((len(ps),len(left)))
   walk(left,d+1); walk(right,d+1)
  walk([orig[n] for n in row],0);seq.append(stream)
 return orig,buckets,hists,seq


def book(c):
 if len(c)==1:return {next(iter(c)):(0,0)}
 return canonical(huffman(c))[0]

def revbits(v,n):
 r=0
 for i in range(n):r=(r<<1)+((v>>i)&1)
 return r


def node_tree(words):
 root={}
 for val,(n,code) in words.items():
  d=root
  for p in reversed(range(n)):d=d.setdefault((code>>p)&1,{})
  d[2]=val
 def flatten(d):
  if 2 in d:return [128+d[2]]
  l=flatten(d[0]);r=flatten(d[1]);return [len(l)]+l+r
 return sum(v<<(8*i) for i,v in enumerate(flatten(root)))

def reslice(source,stride):
 a=source.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef slice')
 b=source.index('theorem unsat (p',a)
 bounds=re.findall(r'def slice\d+ : PLift \(Slice (\d+) (\d+)\)',source[a:b]);lo=int(bounds[0][0]);hi=int(bounds[-1][1])
 parts=[];nodes=[]
 for n in range(lo,hi,stride):
  e=min(n+stride,hi)
  parts.append(f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef slice{n} : PLift (Slice {n} {e}) := ⟨sliceOfCheck (n := {e-n}) (by decide +kernel)⟩\n')
  nodes.append(f'slice{n}.down')
 while len(nodes)>1:
  nodes=[f'(joinSlices {nodes[i]} {nodes[i+1]})' if i+1<len(nodes) else nodes[i] for i in range(0,len(nodes),2)]
 e=source.index(' i lo (by omega))',b)
 h=source.index('(fun i lo hi => ',b)+len('(fun i lo hi => ')
 return source[:a]+''.join(parts)+source[b:h]+nodes[0]+source[e:]

