"""Check source-bound transition tables, word obstructions, physical isotypes and recurrence of coverage."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path
import argparse
import json
from verify_partial_exterior_words import graph
from verify_all_index_exterior import ordered_core
from verify_full_face_collar import ORIGINAL_SHA, read
from physical_word_maps_to_vega13 import H, evaluate, basis, run

BASE=Path(__file__).resolve().parent
def iso(G,T):
 if len(G)!=len(T):return None
 def key(g,v):return len(g[v]),tuple(sorted(len(g[w])for w in g[v]))
 a,b=([key(g,j)for j in range(len(g))]for g in (G,T))
 if sorted(a)!=sorted(b):return None
 def choose(D):
  if not D:return {}
  u=min(D,key=lambda v:len(D[v]))
  for x in sorted(D[u]):
   all_={v:{y for y in p if y!=x and ((u in G[v])==(x in T[y]))}for v,p in D.items()if v!=u}
   if all(all_.values()):
    ans=choose(all_)
    if ans is not None:ans[u]=x;return ans
  return None
 return choose({j:{k for k,tag in enumerate(b)if tag==v}for j,v in enumerate(a)})

def physical(word,e):
 for i in range(2,22):
  pos=0;selected=[]
  for v in ordered_core(i):
   if pos<len(word)and v//i==word[pos]:selected.append(v);pos+=1
  if pos==len(word):return i,(e<<(3*i-1))|sum(1<<v for v in selected)
 raise AssertionError(word)

def row_action(T,vector,letters):
 for c in reversed(letters):
  vector=[x+vector[row[c]]for x,row in zip(vector,T)]
 return vector

def accepted(T,empty,array):
 a=[int(s!=empty)for s in range(len(T))];v=row_action(T,a,(0,1))
 first=[]
 for i in range(len(array)):
  first.append(v[0]);v=row_action(T,v,(0,1,2))
 start=row_action(T,a,(0,1))
 for r in [8]+[4]*6+[2]*11+[1]:
  nxt=row_action(T,start,(0,1,2))
  start=[u-r*z for u,z in zip(nxt,start)]
 assert all(v==0 for v in start)
 return first

def closed(i):
 # Coefficients in physical binomial coordinates, for row i of the actual word.
 coeff={8:[Fraction(221,2)],
        4:list(map(Fraction,('27/2','31/2','20','229/16','41/4','51/16'))),
        2:list(map(Fraction,('-4','12','0','-2','-3','1/2','19/16','11/32','-13/16','-21/32','-3/16'))),
        1:[Fraction(8)]}
 value=sum(b**i*sum(y*comb(i,j)for j,y in enumerate(r))for b,r in coeff.items())
 assert value.denominator==1
 return int(value)

def verify(original,regenerate):
 o=read(original,ORIGINAL_SHA);assert tuple(o['host_Vega13_rows'])==H
 file=BASE/'vega13-and-circular-word-automata.json';raw=file.read_bytes();p=json.loads(raw)
 if regenerate:assert json.loads(json.dumps(run()))==p
 difficult=set(p['difficult_exterior']);rows=p['transition_tables'];ex=p['all_minimal_exclusions']
 assert len(difficult)==35 and len(ex)==39
 lookup={(e,tuple(w))for e,w in ex}
 answer=[221*4*8**j for j in range(45)];states=0
 for k,(T,empty)in rows.items():
  e=int(k);states+=len(T);assert evaluate(T,empty,())
  words=basis(T,empty)
  distinct=[w for w in words if all(e^(1<<j) not in difficult or evaluate(
   *rows[str(e^(1<<j))],w)for j in range(8)if e>>j&1)]
  assert {w for f,w in lookup if f==e}==set(distinct)
  assert all(not evaluate(T,empty,w) and all(evaluate(T,empty,w[:j]+w[j+1:]) for j in range(len(w)))for w in words)
  values=accepted(T,empty,answer);answer=[x+y for x,y in zip(answer,values)]
 assert answer==p['positive_counts'] and answer==[closed(i)for i in range(1,46)]
 assert states==925 and answer[1:4]==[8192,65420,520472]
 # Independently assemble the original size-sixteen double-host census from its actual maps.
 a={int(m)for m in o['maps_to_Vega13']}
 b=set(json.loads((BASE/'original-circular-domains-replay.json').read_bytes())['maximal_domains'])
 assert sum(any(m&u==m for u in a|b)for m in range(65536))==answer[2]
 models=[];members=[]
 for e,w in ex:
  g=graph(w,e)
  for i,h in enumerate(models):
   eq=iso(g,h)
   if eq is not None:break
  else:
   i=len(models);models.append(g);members.append([]);eq=dict(enumerate(range(len(g))))
  assert all(((b in g[a])==(eq[b]in models[i][eq[a]])) for a in range(len(g)) for b in range(len(g)))
  members[i].append(dict(exterior=e,word=''.join('ABC'[x]for x in w),first_physical=physical(w,e)))
 assert len(models)==8
 return dict(original_sha256=ORIGINAL_SHA,registered_automata_sha256=sha256(raw).hexdigest(),
   difficult_exteriors=len(difficult),exact_DFA_states=states,distinct_minimal_presentations=len(ex),
   distinct_induced_graphs=len(models),verified_counts=answer[:12],
   physical_model_classes=[dict(sites=len(g),edges=sum(map(len,g))//2,
   presentations=len(mem),earliest_physical=min(row['first_physical']for row in mem),
   first_presentation=[mem[0]['word'],mem[0]['exterior']])for g,mem in zip(models,members)],
   extra_no_apex_domains=[2**(3*i-1)-a for i,a in enumerate(accepted(*rows['63'],answer)[:9],1)])
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--original',type=Path,default=BASE.parent/'vega16-support-certificates.json')
 p.add_argument('--regenerate',action='store_true');a=p.parse_args()
 print(json.dumps(verify(a.original,a.regenerate),indent=2))
