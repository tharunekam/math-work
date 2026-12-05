"""Bind the exact four replayed certificate files to their canonical reduction."""
from pathlib import Path
from hashlib import sha256
import shutil,subprocess,json,os
from cases import TARGET
here=Path(__file__).resolve().parent
work=here.parent
ready=here/'ready'
lint=work/'lint'
families=['perm3','base','perm4','perm3']
def gate(source,kind):
    rel=Path(kind)/source.name
    path=lint/rel
    if not path.exists():path.symlink_to(source)
    data=source.read_bytes()
    result=json.loads(subprocess.check_output(['python','-I',lint/'lint.py',str(rel),'data/catalog.json'],cwd=lint,text=True))
    assert len(data)<=524288 and result['ok'] and result['errors']==[]
    return {'path':str(rel),'bytes':len(data),'sha256':sha256(data).hexdigest(),'theorem':result['theorem'],'type':result['type']}
def main():
    reduction=ready/'reductions'/(TARGET+'.R1.lean')
    record={'problem':TARGET,'claim':'w241-erdos107-resume-h2','canonical_base':'5dbb5723aa7b8526f006d3357afc53ffe3bee51d',
            'prerequisite_blob':'f67bebbb89b4de94b4caa68a1aabf0163098b3e3','status':'Every submitted source has passed canonical lint; every leaf has passed independent positive LRAT checking. Lean pending.',
            'parent_credit':'Paulo Geyer, upstream reduction 168678','predecessor_worker':'w134','reductions':[gate(reduction,'reductions')],'proofs':[]}
    for i,family in enumerate(families,1):
        srcdir=here/family/'seed0'/f'H{i}'
        name=TARGET+f'.R1.H{i}.lean'
        dest=ready/'proofs'/name
        if not dest.exists():os.link(srcdir/name,dest)
        stats=json.loads((srcdir/'replay.json').read_text())
        row=gate(dest,'proofs')
        assert row['sha256']==stats['lean_sha256'] and stats['lrat_check_exit']==0
        shutil.copyfile(srcdir/'replay.json',here/'evidence'/f'H{i}.json')
        record['proofs'].append({**row,'finite_replay':stats})
    (ready/'manifest.json').write_text(json.dumps(record,indent=2)+'\n')
    print([(e['bytes'],e['finite_replay']['replay_counts']['learned_clauses']) for e in record['proofs']])
if __name__=='__main__':main()
