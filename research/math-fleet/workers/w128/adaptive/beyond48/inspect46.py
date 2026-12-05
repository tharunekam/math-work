"""Hash each deterministic Lean source in memory and produce a structural join test."""
import gzip
import hashlib
import json
from pathlib import Path
import zipfile
from prepare46 import cubedata, generate, overall, source, prefix, xyz, PARENT
HERE=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
if __name__=='__main__':
    manifest={'numeric_archive':sha((HERE/'classification46.zip').read_bytes()),'cubes':{},'source_bytes':0}
    parts=0;allhash=hashlib.sha256()
    for i in range(96):
        hashes={}
        def record(n,s):
            b=s.encode();hashes[n]=sha(b);manifest['source_bytes']+=len(b)
            allhash.update(n.encode()+b'\0'+b)
        ls=generate(i,cubedata(i,HERE/'classification46.zip'),record)
        parts+=len(ls)
        manifest['cubes'][i]={'parts':len(ls),'aggregate_sha256':sha(json.dumps(hashes,sort_keys=True,separators=(',',':')).encode())}
    final=overall();manifest['parts']=parts;manifest['joins']=96
    manifest['ordered_source_digest']=allhash.hexdigest();manifest['final_sha256']=sha(final.encode())
    (HERE/'source-manifest46.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print({k:v for k,v in manifest.items() if k!='cubes'},flush=True)
    term=final.split('theorem allCases : Branch [] [] := ')[1].split('\n')[0]
    binders=[]
    for i in range(96):
        fixed=prefix(i);Y=[x for x,v in reversed(fixed) if v];N=[x for x,v in reversed(fixed) if not v]
        binders.append(f'(c{i} : Branch {xyz(Y)} {xyz(N)})')
        term=term.replace(f'R46Cube{i:02d}.checked',f'c{i}')
    thm='theorem allSignatures\n    '+'\n    '.join(binders)+' : Branch [] [] :=\n  '+term
    test=source(['ReplayBase46'],PARENT+'.Validation',[thm,'#print axioms allSignatures'])
    (HERE/'StructureTest46.lean').write_text(test)
