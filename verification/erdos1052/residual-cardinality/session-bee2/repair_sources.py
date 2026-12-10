"""Make slice joins explicit while preserving the original theorem declarations."""
from pathlib import Path
import argparse,hashlib,json,re
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--original',type=Path,default=root/'packet/sources')
parser.add_argument('--output',type=Path,default=root/'repaired')
parser.add_argument('--receipt',type=Path,default=root/'source-repair.json')
args=parser.parse_args()
original=args.original;out=args.output;out.mkdir(parents=True,exist_ok=True)
changes=[]
def sha(b):return hashlib.sha256(b).hexdigest()
for path in original.glob('ResidualSix*.lean'):
 data=path.read_bytes();text=data.decode()
 if not re.search(r'^  (?:\()?finishSlices5911 \(joinSlices5911|^  \(joinSlices5911',text,re.M):
  continue
 theorem=re.search(r'theorem (\w+) : ([^\n]+) :=\n',text)
 if not theorem:raise ValueError(path)
 name,typ=theorem.groups()
 is_full=name.startswith('six_range_')
 parts=re.findall(r'\b(six\d+From\d+To\d+|sixNumerator\d+At\d+|step\d+)\b',text[theorem.end():])
 slots=[]
 for n in parts:
  for p in [path, *original.glob('*.lean')]:
   other=p.read_text()
   m=re.search(r'theorem '+n+r' : rangeSlice5911 \(sixSlice4d7f (\d+) (\d+)\) (\d+) (\d+) = ([^\n]+) :=',other)
   if m:
    N,k,first,count,result=m.groups();slots.append((n,int(N),int(k),int(first),int(count),result));break
  else:raise ValueError(n)
 first_item=slots[0]; N,k,first=first_item[1:4]; count=first_item[4]; result=first_item[5];previous=first_item[0]
 rows=[]
 for n,nn,kk,start,length,right in slots[1:]:
  assert (nn,kk,start)==(N,k,first+count) and right=='[]'
  newcount=count+length;newname='joined'+str(newcount)
  rows += [f'  have {newname} : rangeSlice5911 (sixSlice4d7f {N} {k}) {first} {newcount} = {result} :=',
    f'    joinSlices5911 (f := sixSlice4d7f {N} {k}) (first := {first})',
    f'      (leftCount := {count}) (rightCount := {length}) (xs := {result}) (ys := [])',
    f'      {previous} {n}']
  count=newcount;previous=newname
 if is_full:
  assert first==0
  rows += [f'  exact finishSlices5911 (f := sixSlice4d7f {N} {k}) (count := {count}) (xs := {result}) {previous}']
 else:rows += [f'  exact {previous}']
 new=text[:theorem.start()]+f'theorem {name} : {typ} := by\n'+'\n'.join(rows)+'\n\nend ResidualEffectiveBound\n'
 if 'set_option maxRecDepth 40000' not in new:
  new=new.replace('theorem '+name,'set_option maxRecDepth 40000 in\ntheorem '+name,1)
 b=new.encode();(out/path.name).write_bytes(b)
 changes.append({'module':path.stem,'theorem':name,'type':typ,'original_sha256':sha(data),'derived_sha256':sha(b),'operation':'Make existing adjacent-slice concatenations explicit in the identical theorem type'})
args.receipt.write_text(json.dumps({'session':'sess-20261209-2356-bee2','source_packet_sha256':'cfc479252aa8689d1a192d0f5721614cb0889ca6a38cb43966154faa47121d62','changed_modules':changes},indent=2)+'\n')
print(f'Made the existing joins explicit in {len(changes)} modules.')
