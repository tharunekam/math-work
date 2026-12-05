"""Factor exact checked fragments into small Lean modules, proving byte-for-byte source reconstruction."""
from pathlib import Path
import hashlib,json,re,sys
sha=lambda b:hashlib.sha256(b).hexdigest()
def split(source,dest,chunk_size):
 raw=source.read_text();m=source.stem;assert re.fullmatch('F6Strength[0-9]+',m)
 front,sep,rest=raw.partition('private def tape_');assert sep
 rest=sep+rest
 pat=r'private def tape_(closed_[yn]+) : Tree := [^\n]+\n\ntheorem \1 : Excluded [^\n]+ :=\n  exclude_tree _ tape_\1 \(by decide \+kernel\)\n'
 groups=[];cursor=0;glue=[]
 for match in re.finditer(pat,rest):
  between=rest[cursor:match.start()];assert not between.strip();glue.append(between);groups.append(match.group());cursor=match.end()
 joins=rest[cursor:];assert joins.strip().startswith('theorem closed_') and '#print axioms closed_root' in joins
 assert (front+''.join(g+v for g,v in zip(glue,groups))+joins).encode()==source.read_bytes()
 ns=re.search(r'^namespace (\S+)$',front,re.M)[1]
 start=f'namespace {ns}\nopen Green17FastPropagation Green17FastPropagation.F6\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
 suffix='\nend '+ns+'\n';base=m+'Base';(dest/(base+'.lean')).write_text(front+suffix)
 names=[]
 for i in range(0,len(groups),chunk_size):
  name=m+f'Part{i//chunk_size:03}';names.append(name)
  (dest/(name+'.lean')).write_text('import '+base+'\n'+start+'\n'.join(groups[i:i+chunk_size])+suffix)
 (dest/(m+'.lean')).write_text(''.join('import '+n+'\n' for n in names)+start+joins.lstrip())
 mods=[base,*names,m]
 return dict(original=sha(source.read_bytes()),theorems=len(groups),groups_per_module=chunk_size,modules=mods,module_sha256={n:sha((dest/(n+'.lean')).read_bytes()) for n in mods})
if __name__=='__main__':
 d=Path(sys.argv[1]);d.mkdir(exist_ok=True);records=[split(Path(p),d,8) for p in sys.argv[2:]];print(json.dumps(records,indent=2))
