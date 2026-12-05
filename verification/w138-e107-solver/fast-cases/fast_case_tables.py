"""Arithmetic replacement of every real case packet; compare all original cells and tail semantics."""
from pathlib import Path
import json,re,hashlib,sys
sys.set_int_max_str_digits(0)
from fast_tables import dec,encode,decode,numeral_table
def fast_cases(s):
 old='by_cases b : (W93Proof.opp v) % 2 = 1 <;> simp_all <;> omega'
 assert s.count(old)==1
 s=s.replace('/- Finite sixteen-point certificate','/-! Finite sixteen-point certificate').replace(old,old.removesuffix(' <;> omega'))
 stats={};inject=True
 for base in ['lit','reason','pair']:
  ms=list(re.finditer(r'(?m)^def '+base+r'(\d+) : Array Nat := #\[([^\n]*)\]\n',s));assert ms
  read=re.search(r'(?m)^def '+base+r'Read [^\n]+\n',s);assert read
  group=int(re.search(r'getD \(i % (\d+)\) 0',read[0])[1]);n=min(group,32)
  vals=[[int(x,0) for x in m[2].split(',')] for m in ms];assert all(len(v)==group for v in vals[:-1])
  data=sum(vals,[]);t=len(ms)*group;full=data+[0]*(t-len(data));codes=[encode(full[k:k+n],n) for k in range(0,t,n)]
  assert all(decode(codes[k//n],n,k%n)==x for k,x in enumerate(full))
  name='w'+base;table=numeral_table(name,codes,4)
  read1=f'def {base}Read (i : Nat) : Nat :=\n  let k := min (i / {group}) {len(ms)-1} * {group} + i % {group}\n  fastValue ({name}Read (k/{n})) {n} (k%{n})\n'
  s=s[:ms[0].start()]+(dec if inject else '')+table+read1+s[read.end():];inject=False
  stats[base]={'checked':len(data),'slots':t,'maxPackedBits':max(z.bit_length() for z in codes)}
 pat=re.compile(r'(?m)^def physical : Array Nat := #\[([^\n]*)\]')
 m=pat.search(s)
 if m:
  a=[int(v,0) for v in m[1].split(',')];w=max(a).bit_length();b=sum(x<<(i*w) for i,x in enumerate(a))
  assert all((b>>(w*i))%(1<<w)==x for i,x in enumerate(a)) and b>>(w*len(a))==0
  assert s.count('physical.getD i 0')==1
  s=pat.sub(f'def physicalCode (i : Nat) : Nat := ({hex(b)} >>> ({w}*i)) % {1<<w}',s).replace('physical.getD i 0','physicalCode i')
  stats['physical']={'checked':len(a),'width':w,'tail':0}
 return s,stats
if __name__=='__main__':
 import subprocess
 base=Path('../w138-split/package');out=Path('faster-leaves');(out/'proofs').mkdir(exist_ok=True,parents=True)
 for comp in ['data','tools','reductions']:
  f=out/comp
  if not f.exists(): f.symlink_to((base/comp).resolve())
 rows=[]
 for n in ('H4','H2.R1.H1','H2.R1.H2'):
  f=next(p for p in (base/'proofs').glob('*.lean') if p.name.endswith('H3.R2.H1.R1.'+n+'.lean'))
  raw=f.read_text();new,stats=fast_cases(raw);d=out/'proofs'/f.name;d.write_text(new)
  r=subprocess.run(['python','-I','tools/lint.py','proofs/'+f.name,'data/catalog.json'],cwd=out,capture_output=True,text=True)
  rows.append({'target':f.stem,'oldBytes':len(raw.encode()),'bytes':len(new.encode()),'sha256':hashlib.sha256(d.read_bytes()).hexdigest(),'git_blob':subprocess.check_output(['git','hash-object',str(d)],text=True).strip(),'entries':stats,'lint':r.returncode,'output':r.stdout+r.stderr})
  print(n,rows[-1]['bytes'],r.returncode,flush=True)
 (out/'FAST_CASES.json').write_text(json.dumps(rows,indent=2)+'\n')
