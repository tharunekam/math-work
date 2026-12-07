"""Generate direct Init.Prelude proof terms for a specified collection of solved W02 AP20464 alternatives."""
from pathlib import Path
import argparse,hashlib,json
from collections import OrderedDict
p=argparse.ArgumentParser();p.add_argument('output',type=Path);p.add_argument('solved',nargs='+',type=int);a=p.parse_args();here=Path(__file__).resolve().parent;hot=Path('/home/agent/w117-compact-core');plan=json.loads((here/'case178-plan.json').read_text());base=json.loads((here/'nine-source-input.json').read_text());known=a.solved;order=plan['order'];four=[262,249,230,171];assert all(x in order for x in known) and len(set(known))==len(known)
remaining=[x for x in order if x not in known];stem=a.output.stem;geom=(hot/'FourRedNine.lean').read_text();common=geom.split('theorem four_implies_nine')[0].replace('W117FourRedNine',stem);inp=base['inputs'][:3]+[[ -l for l in plan['choices'][order.index(x)]] for x in known];pidx={x:21606+i for i,x in enumerate(known)}
def eq(l):return f'Eq (f {abs(l)-1}) Bool.'+('true' if l>0 else 'false')
def emit(name,assumptions,end):
 facts={l:'given'+str(abs(l)) for l in assumptions};decls=OrderedDict();lets=[];hints=[]
 def add_lit(l,src,terms,dep,final=False):
  routine='proof'+str(src) if isinstance(src,int) and src>=21603 else src;target=' '.join([str(routine),*['contra' if not final and k==-l else facts[k] for k in terms]]);hints.append(dep)
  if isinstance(src,int) and src>=21603:decls[src]='    (proof'+str(src)+' : '+' → '.join(eq(-q) for q in inp[src-21603])+' → False)'
  if final:return target
  nm='derived'+str(abs(l));lets.append('  let '+nm+' : '+eq(l)+' := '+('yes' if l>0 else 'no')+' (fun contra => '+target+')');facts[l]=nm
 add_lit(-166,21603,[262,249,230,166],21603);add_lit(-204,21604,four+[204],21604);add_lit(201,21605,four+[-201],21605)
 final=''
 for cell in order:
  if cell==end:
   j=pidx[cell];final=add_lit(None,j,[-q for q in inp[j-21603]],j,True);break
  if cell in known:
   j=pidx[cell];add_lit(-cell,j,[-q for q in inp[j-21603]],j)
  elif end is not None:raise RuntimeError('a previous still-open choice prevents a global five-red consequence')
 if end is None:
  add_lit(-198,'M.red 197 32 (Eq.refl _)',[198,230,262],7824);add_lit(-210,'M.red 170 39 (Eq.refl _)',[171,210,249],9253);add_lit(-186,'M.red 170 15 (Eq.refl _)',[171,186,201],3853);final='M.blue 131 6 (Eq.refl _) '+' '.join(facts[-v] for v in range(132,229,6));hints.append(20464)
 return ('theorem '+name+' (f : Nat → Bool)'+(' (M : W117Source.Model f)' if end is None else '')+'\n'+'\n'.join(decls.values())+'\n'+'\n'.join('    ('+facts[k]+' : '+eq(k)+')' for k in assumptions)+'\n    : False :=\n'+'\n'.join(lets)+'\n  '+final+'\n',hints)
allass=four+[-v for v in remaining];body,hints=emit('four_requires_remaining',allass,None);stat={'four':four,'solved':known,'remaining':remaining,'inputs':inp,'hints':hints,'source_sha256':plan['formula_sha256'],'whole_historical_178':False};names=['four_requires_remaining'];stat['global_fives']={}
for c in order:
 if c not in known:break
 nm='global_red'+str(c);v,h=emit(nm,four+[c],c);names.append(nm);body+='\n'+v;stat['global_fives'][str(c)]=h
s=common+body+'\nend '+stem+'\n\n'+'\n'.join('#print axioms '+stem+'.'+n for n in names)+'\n';a.output.write_text(s);a.output.with_suffix('.inputs.json').write_text(json.dumps(stat,indent=2)+'\n')
