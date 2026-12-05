"""Reproduce Frohmader, Construction 2.1, n=13 (3*4+1).
Number the points 0..12 by increasing row from bottom, then column;
column 0 holds the unique point in the top row. In a mixed row the
specified 'high' color is above the other color.
"""
from itertools import combinations, product
from collections import Counter
import hashlib,json,subprocess,sys
V=list(range(13))
col=[v%3 for v in V]
row=[v//3 for v in V]
T=list(combinations(V,3)); Q=[list(combinations(q,3)) for q in combinations(V,4)]
def cases():
 for bits in product((0,1),repeat=7):
  # 1 red, 0 blue, -1 uncolored bottom. Highest in every column is red.
  color=[-1]*3+list(bits[:6])+[bits[6],1,1,1]
  # Every initial segment from the top through the second-lowest row.
  if any(any(red[c]>red[(c-1)%3]+(c==0) for c in range(3))
         for r in (4,3,2,1)
         for red in [[sum(color[v]==1 and row[v]>=r and col[v]==c for v in V) for c in range(3)]]): continue
  mixed=[r for r in (1,2,3) if len({color[v] for v in V if row[v]==r})==2]
  for high_colors in product((0,1),repeat=len(mixed)):
   high=dict(zip(mixed,high_colors));height=[(row[v],int(high.get(row[v])==color[v])) for v in V]
   def edge(t):
    cs={col[v] for v in t}
    if len(cs)==3: return True
    if len(cs)==1:
     a,b,_=sorted(t,key=lambda v:height[v],reverse=True)
     return color[a]!=color[b]
    both=next(c for c in cs if sum(col[v]==c for v in t)==2)
    one=next(v for v in t if col[v]!=both)
    a,b=sorted((v for v in t if col[v]==both),key=lambda v:height[v],reverse=True)
    if color[a]==1 and col[one]==(both+1)%3: return False
    if color[a]==0 and col[one]==(both-1)%3: return False
    # Highest point in each occupied column is a or one. The two lowest
    # points are in the same column exactly when one lies above a.
    left,right=(a,one) if col[one]==(both+1)%3 else (one,a)
    return not (color[left]==0 and color[right]==1 and height[one]>height[a])
   es={t for t in T if edge(t)}
   assert len(es)==174 and not any(all(t in es for t in q) for q in Q)
   yield str(sum(1<<i for i,t in enumerate(T) if t in es)),es
if __name__=='__main__':
 reports=[]
 for mask,es in cases():
  r=subprocess.run([sys.argv[1],'5000000'],input=''.join(' '.join(map(str,t))+'\n' for t in sorted(es)),text=True,capture_output=True,check=True)
  w=r.stdout.splitlines()[-1].split()
  reports.append({'mask':mask,'nodes':int(w[1]),'rejected_leaves':int(w[3]),'state':w[5]})
 assert len(reports)==108 and len({r['mask'] for r in reports})==108
 print(json.dumps(reports,separators=(',',':')))
