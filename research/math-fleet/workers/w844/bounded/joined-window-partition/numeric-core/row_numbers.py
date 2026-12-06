from pathlib import Path
import ast, json, re, sys
sys.set_int_max_str_digits(0)
d=Path(__file__).resolve().parent
s=(d/'JoinedNumericCore.lean').read_text()
nums={}
for q in ('PLm','NLm','RLm','MLm'):
 data=re.search(r'^def '+q+r'\s*:.*?:=\s*(.+)$',s,re.M)[1]
 nums[q]=ast.literal_eval(data)
def pattern(p,depth):
 return ((1<<(p*(1<<depth)))-1)//((1<<p)-1)
def count(mask,a,b):
 return ((mask>>a) & ((1<<max(0,b-a))-1)).bit_count()
def run(A,S):
 high=(1<<S)-1
 primal=high;rough=nums['RLm'];total=0;x=30110134441897;y=31110
 states=[(0,rough,primal,0)]
 for ix,p in enumerate(nums['MLm']):
  w=x//p
  if w//(2*A+1)<=p:break
  a=y//p+1;b=y+1
  rough&=((1<<b)-1)^pattern(p,(b//p).bit_length())
  if p>=17:
   u=max(a,min(b,w//(2*(A+S)+1)+1));v=max(a,min(b,w//(2*A+1)+1))
   for base,sign in ((nums['PLm'],1),(nums['NLm'],-1)):
    mask=rough&base
    total+=sign*count(mask,a,u)*primal.bit_count()
    hits=(mask>>u)&((1<<(v-u))-1)
    while hits:
     bit=hits&-hits
     q=u+bit.bit_length()-1;stop=(w//q+1)//2-A
     assert 0<=stop<=S
     total+=sign*count(primal,0,stop)
     hits^=bit
  primal &= ~ (pattern(p,((S+p)//p).bit_length()) >> ((A+(p+1)//2)%p)) & high
  if (ix+1)%48==0 or ix+1==len(nums['MLm']):states.append((ix+1,rough,primal,total))
 return total,states
def key(v):return format(v,'x')
rows=[]
for a in (983040,1015808):
 v,st=run(a,32768);rows.append({'A':a,'S':32768,'delta':v,'stages':[[i,key(r),key(m),t] for i,r,m,t in st]});print(a,v,len(st))
assert sum(r['delta'] for r in rows)==-7005722071
(d/'two-segment-arrays.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
