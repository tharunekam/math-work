"""Verify maximum-set-preserving surjective homomorphisms to the nine-core."""
from equality_face import N,MEM
H=23958
import re,json,sys,ast
C=5126
def onto(S,I):
 V=sorted(MEM(S),key=lambda v:-(N[v]&S).bit_count())
 color={}
 def search(k,used):
  if k==len(V):return color.copy() if used==H else None
  if (H^used).bit_count()>len(V)-k:return None
  u=V[k];allowed=C if I>>u&1 else H^C
  for v in sorted(MEM(allowed),key=lambda v:bool(used>>v&1)):
   if all(not (N[x]>>u&1) or N[v]>>y&1 for x,y in color.items()):
    color[u]=v;ans=search(k+1,used|(1<<v))
    if ans is not None:return ans
    del color[u]
  return None
 return search(0,0)
def main():
 log=open(sys.argv[1]).read();data=[];failed=[]
 for block in log.split('support ')[1:]:
  S=int(block.split()[0])
  if '\nunsat' in block:data.append([S,[]]);continue
  bas=ast.literal_eval(re.search(r'possible bases (\[.*?\])',block)[1])
  maps=[]
  for I in bas:
   mp=onto(S,I)
   if mp is None:failed.append([S,I]);continue
   assert set(mp)==set(MEM(S)) and set(mp.values())==set(MEM(H))
   assert sum(1<<x for x in mp if C>>mp[x]&1)==I
   assert all(N[mp[u]]>>mp[v]&1 for u in mp for v in mp if N[u]>>v&1)
   maps.append([I,[mp[v] for v in MEM(S)]])
  data.append([S,maps])
 print(json.dumps({'core':H,'cells':C,'representatives':data,'failed':failed},separators=(',',':')))
if __name__=='__main__':main()
