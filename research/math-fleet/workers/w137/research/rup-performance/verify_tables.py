"""Read the emitted Lean hexadecimal digits and recover each public certificate table entry."""
import hashlib,json,re,sys
from pathlib import Path
original,packed,dest=sys.argv[1:];original=Path(original);packed=Path(packed);a=original.read_text();b=packed.read_text();checks={}
for prefix in ['lit','reason','pair','setPair','groupIndex','litPair','reasonPair','reasonHi']:
 arr=re.findall('^def '+prefix+r'\d+ : Array Nat := #\[([^\]]*)\]$',a,re.M);pg=re.findall('^private def '+prefix+r'Block\d+ \(q : Nat\) : Nat × Nat := (.*)$',b,re.M)
 if not arr:continue
 assert pg,prefix
 expected=[int(x,0) for xs in arr for x in xs.split(',')];pairs=[(int(u,16),int(v,16)) for line in pg for u,v in re.findall(r'\(0x([a-f0-9]+),0x([a-f0-9]+)\)',line)]
 # Number of values per block and offset decoding agree with the expressions in the emitted source.
 body=b.split('def '+prefix+'Read (i : Nat) : Nat :=',1)[1].split('\n\n')[0];k=re.search(r'let q := i >>> (\d+)\n  let k := i &&& (\d+)',body);n=1<<int(k[1]);assert int(k[2])==n-1 and len(pairs)==(len(expected)+n-1)//n
 for i,(target) in enumerate(expected):
  tag,dat=pairs[i//n];j=i%n
  if tag<65536:shift=tag*j;width=tag
  elif 'let offsetCode := tag-65536' in body:
   meta=tag-65536;stride=meta%32;marks=meta>>(5+stride*j);shift=marks%(1<<stride);width=((marks>>stride)%(1<<stride))-shift
  else:
   marks=(tag-65536)>>(16*j);shift=marks%65536;width=((marks>>16)%65536)-shift
  assert (dat>>shift)% (1<<width)==target,(prefix,i)
 checks[prefix]=len(expected)
result={'input_sha256':hashlib.sha256(original.read_bytes()).hexdigest(),'candidate_sha256':hashlib.sha256(packed.read_bytes()).hexdigest(),'candidate_bytes':packed.stat().st_size,'checked_entries':checks,'all_match':True};Path(dest).write_text(json.dumps(result,indent=2)+'\n');print(result)
