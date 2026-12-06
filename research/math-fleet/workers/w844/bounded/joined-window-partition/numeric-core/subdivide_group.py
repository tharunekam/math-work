"""Render small exact Lean subblocks and recombine them to the unchanged original row."""
from pathlib import Path
import argparse, ast, re, json, hashlib
p=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument("j",type=int,choices=[0,1]);parser.add_argument("index",type=int,choices=range(8))
parser.add_argument("--chunk",type=int,default=6)
args=parser.parse_args();j,i=args.j,args.index;sub=args.chunk
namespace="W844MiddleSlice4_1.RowCertificate"
x,y,A,S=30110134441897,31110,983040+32768*j,32768
src=(p/'row_numbers.py').read_text().split('rows=[]')[0].replace('(ix+1)%48==0','True')
env={'__file__':str(p/'row_numbers.py')};exec(compile(src,'<row evaluator>','exec'),env)
total,states=env['run'](A,S);primes=env['nums']['MLm']
start=i*48;stop=min(len(primes),start+48);cuts=list(range(start,stop,sub))+[stop]
group=f'Sub{j}_{i}';base=f'{namespace}.{group}'
def mod(n,deps,body,prints):
 s='module\n'+''.join('public import '+a+'\n' for a in deps)+'\n@[expose] public section\nnamespace '+base+'\nopen W844MiddleSlice4_1.W844Large4 W844MiddleSlice4_1.SegmentSplit\n'+body+'\nend '+base+'\n'+''.join('#print axioms '+base+'.'+nm+'\n' for nm in prints);(p/(n+'.lean')).write_text(s);return {'name':n,'sha256':hashlib.sha256(s.encode()).hexdigest(),'depends':deps}
values=[]
def scalar(k,rough):
 if k==0 and i==0:return 'RLm' if rough else '(2^32768-1)'
 if k==0 or k==len(cuts)-1:
  ind=i+(k>0);return ('rough'+str(ind)) if rough else f'mask{j}_{ind}'
 return ('r' if rough else 'm')+str(k)
for k,b in enumerate(cuts):
 if k not in (0,len(cuts)-1):
  values+=['def r'+str(k)+' : Nat := 0x'+format(states[b][1],'x'),'def m'+str(k)+' : Nat := 0x'+format(states[b][2],'x')]
 if k<len(cuts)-1:
  values+=['def primes'+str(k)+' : List Nat := ['+','.join(map(str,primes[b:cuts[k+1]]))+']']
mods=[mod(group+'Values',['RowSharedValues'],'\n'.join(values),[])]
nums=[];forms=[]
for k,(a,b) in enumerate(zip(cuts,cuts[1:])):
 val=states[b][3]-states[a][3];nums.append(val);nm='unit'+str(k)
 form=f'block {x} {y} {A} {S} PLm NLm primes{k} {scalar(k,True)} {scalar(k,False)} = ⟨{scalar(k+1,True)}, {scalar(k+1,False)}, ({val} : Int), false⟩'
 forms.append(form)
 mods.append(mod(group+nm,[group+'Values'],f'set_option maxRecDepth 200000 in\nset_option maxHeartbeats 4000000 in\nnoncomputable def {nm} : PLift ({form}) := ⟨by decide +kernel⟩',[nm]))
n=len(nums)
sum_parts=[]
for k in reversed(range(n)):
 rest=' ++ '.join(f'primes{b}' for b in range(k,n))
 form=f'block {x} {y} {A} {S} PLm NLm ({rest}) {scalar(k,True)} {scalar(k,False)} = ⟨{scalar(n,True)}, {scalar(n,False)}, ({sum(nums[k:])} : Int), false⟩'
 proof=f'unit{k}.down' if k==n-1 else f'block_join {x} {y} {A} {S} PLm NLm _ _ _ _ _ _ _ _ _ _ unit{k}.down join{k+1}'
 sum_parts.append(f'theorem join{k} : {form} :=\n  {proof}')
original=(p/f'Row_check{j}_{i}.lean').read_text().split(' : PLift (',1)[1].split(') := ⟨by',1)[0].replace('ℤ','Int').replace('ℕ','Nat')
sum_parts.append(f'theorem registered_group : {original} := join0')
mods.append(mod(group+'Full',[group+'unit'+str(k) for k in range(n)]+['BlockConcatenate'],'\n\n'.join(sum_parts),['registered_group']))
(p/(group+'-modules.json')).write_text(json.dumps({'original_group':'check'+str(j)+'_'+str(i),'cut_indices':cuts,'totals':nums,'modules':mods},indent=2)+'\n')
print(len(mods),cuts,nums,sum(nums))
