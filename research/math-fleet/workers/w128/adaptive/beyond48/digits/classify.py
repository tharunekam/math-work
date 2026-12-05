"""Generate an independently checkable packed-arithmetic proof for any one classification cube."""
from pathlib import Path
import argparse,hashlib,json,os,subprocess,sys,time
from benchmark import BASE,D,ROWS,get_case
NAMESPACE='FourTermInterval.AffineCover.DigitCover'
HEADER='set_option maxRecDepth 100000\nset_option maxHeartbeats 0'
def wrap(imports,ns,lines):return '\n\n'.join(['\n'.join('import '+x for x in imports),'namespace '+ns,HEADER,*lines,'end '+ns,''])
def atom(i):
 m,w,q,a,d=ROWS[i];code=sum(BASE**x for x in range(a,a+w*d,d))
 return f'def r{i} : Row 45 bankWith32 := ⟨⟨{a},{d},{w},{w-q},1⟩,0x{code:x},by decide +kernel,by decide +kernel⟩'
def prepare(dest,num,selective=False):
 dest.mkdir(parents=True,exist_ok=True);obj=get_case(num);actual=set();parts=[]
 def gather(t):
  if t[0]=='s':gather(t[2]);gather(t[3])
  elif t[0]=='c':actual.add(t[1])
  elif t[0]=='l':actual.update(i for i,p in t[2])
 gather(obj['tree'])
 groupby=32
 stem=f'Cube{num:02d}Atoms' if selective else 'Rows45'
 for group in sorted({x//groupby for x in actual}):
  name=f'{stem}_{group:02d}';parts.append(name)
  iset=[i for i in range(group*groupby,min(len(ROWS),(group+1)*groupby)) if not selective or i in actual]
  (dest/(name+'.lean')).write_text(wrap(['DigitClassBase'],NAMESPACE+'.Atoms',[atom(i) for i in iset]))
 codes={i:sum(BASE**x for x in range(45) if ROWS[i][0]>>x&1) for i in actual}
 leaves=[];joins=[]
 def rec(t,yes,no):
  ty=f'Classification46.Branch {yes} {no}'
  if t[0]=='s':
   _,i,on,off=t
   x,a=rec(on,[i,*yes],no);y,b=rec(off,yes,[i,*no])
   expr=f'(Classification46.split {i} {x} {y})'
   if a+b<20:return expr,a+b
   tag='j'+str(len(joins));joins.append(f'private theorem {tag} : {ty} :=\n  {expr}');return tag,1
  tag='l'+str(len(leaves))
  if t[0]=='e':proof=f'Classification46.exception{t[1]} (by decide +kernel)'
  else:
   den,ws=(0,[(t[1],1)]) if t[0]=='c' else t[1:]
   assert sum(c for i,c in ws)<BASE
   code=sum(c*codes[i] for i,c in ws)
   xs=', '.join(f'(Atoms.r{i},{c})' for i,c in ws)
   proof=f'classLeaf (d := {den}) (z := 0x{code:x}) [{xs}] (by decide +kernel)'
  leaves.append(f'theorem {tag} : {ty} :=\n  {proof}')
  return tag,1
 yy=[i for i,v in reversed(obj['fixed']) if v];nn=[i for i,v in reversed(obj['fixed']) if not v]
 result,_=rec(obj['tree'],yy,nn);name=f'PackedCube{num:02d}'
 theorem=f'theorem finished : Classification46.Branch {yy} {nn} := {result}'
 leafparts=[]
 for lo in range(0,len(leaves),10):
  nm=f'{name}Leaf{lo//10:03d}';leafparts.append(nm)
  (dest/(nm+'.lean')).write_text(wrap(parts,NAMESPACE+'.'+name,leaves[lo:lo+10]))
 (dest/(name+'.lean')).write_text(wrap(leafparts,NAMESPACE+'.'+name,[*joins,theorem,'#print axioms finished']))
 return parts+leafparts,name,{'cube':num,'ordinary_or_exception_leaves':len(leaves),'unique_rows':len(actual),'leaf_modules':len(leafparts)}
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--cube',type=int,default=46);p.add_argument('--selective',action='store_true');p.add_argument('--dest',type=Path,required=True);a=p.parse_args()
 print(prepare(a.dest,a.cube,a.selective))
