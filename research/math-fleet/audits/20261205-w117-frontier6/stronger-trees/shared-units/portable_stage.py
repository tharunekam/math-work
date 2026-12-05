"""Split exact emitted proof bodies and external joins while preserving each theorem text."""
import hashlib,json,re,sys
from pathlib import Path
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def produce(source,stage,per=6):
    raw=source.read_text();before,sep,rest=raw.partition('private def tree_');assert sep;rest=sep+rest;name=source.stem
    assert re.fullmatch(r'F6Shared[0-9]+',name);ns=re.search(r'^namespace (\S+)$',before,re.M)[1];end='\nend '+ns+'\n'
    rx=r'private def tree_([yn]+|root) : Tree := [^\n]+\n\ntheorem at_\1 : ExcludedState [^\n]+ :=\n  exclude_state _ tree_\1 \(by decide \+kernel\)\n'
    groups=[];spacing=[];at=0
    for m in re.finditer(rx,rest):
        d=rest[at:m.start()];assert not d.strip();spacing.append(d);groups.append(m.group());at=m.end()
    joins=rest[at:];assert joins.startswith('\ntheorem at_') and '#print axioms closed\n' in joins
    meta=json.loads((source.parent/'lean-independent.json').read_bytes())
    assert sha(source)==meta['lean_source_sha256'] and len(groups)==meta['separate_decision_groups']
    assert before+''.join(s+g for s,g in zip(spacing,groups))+joins==raw
    modules=[];hashes={}
    for i in range(0,len(groups),per):
        mod=name+'Cells'+str(i//per).zfill(3);modules.append(mod)
        f=stage/(mod+'.lean');f.write_text(before+'\n'.join(groups[i:i+per])+end);hashes[mod]=sha(f)
    f=stage/(name+'.lean');f.write_text(''.join('import '+x+'\n' for x in modules)+before.partition('\n')[2]+joins.lstrip());hashes[name]=sha(f)
    return dict(original_sha256=sha(source),original_postfix_sha256=meta['original_postfix_sha256'],geometry_rows=meta['geometry_rows'],original_conflicts=meta['source_conflicts'],original_forks=meta['forks'],groups=len(groups),external_joins=meta['separate_kernel_joins'],modules=modules+[name],hashes=hashes)
if __name__=='__main__':
    stage=Path(sys.argv[1]);stage.mkdir(exist_ok=True)
    print(json.dumps([produce(Path(f),stage) for f in sys.argv[2:]],indent=2))

