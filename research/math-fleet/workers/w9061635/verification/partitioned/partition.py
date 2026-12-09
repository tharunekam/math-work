import json, math, pathlib, re
p=pathlib.Path(__file__).resolve().parent
s=(p/'Registered.lean').read_text()
ps=json.loads(re.search(r'private def allowed : List ℕ := (\[.*?\])',s)[1])
w=int(re.search(r'private def witness : ℕ := (\d+)',s)[1]);B=w*(w+1)
minima=[[math.prod(ps[i:i+k]) for k in range(25)] for i in range(len(ps)+1)]
def feasible(i,k,a):
 return k <= len(ps)-i and a*minima[i][k]<=B
def number(i,k,a):
 if k==0:return B//a
 n=0
 for j in range(i,len(ps)-k+1):
  if not feasible(j,k,a):break
  n+=number(j+1,k-1,a*ps[j])
 return n
def build(limit):
 tasks=[]
 def node(i,k,a,n):
  if n<=limit:
   t=(i,k,a,n,None);tasks.append(t);return len(tasks)-1
  left=number(i+1,k-1,a*ps[i])
  ix=node(i+1,k-1,a*ps[i],left);jx=node(i+1,k,a,n-left)
  t=(i,k,a,n,[ix,jx]);tasks.append(t);return len(tasks)-1
 node(0,24,1,1310494)
 return tasks

if __name__=='__main__':
 q=build(1400);print(len(q),len([t for t in q if t[4] is None]),max(t[0] for t in q))
 (p/'partition-1400.json').write_text(json.dumps(q,separators=(',',':'))+'\n')
