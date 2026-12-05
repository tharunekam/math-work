"""Bind all normalized files to the seven accepted files, including each edited line."""
import argparse
import json
import re
import zipfile
from pathlib import Path
from stock_chain import LEAVES, RED, INNER, blob, sha, read_zip, verify, RED_ARCHIVE

def compare(package, normalized):
    with zipfile.ZipFile(package) as b:
        tree=verify(b)
        rows={}
        red=read_zip(b.read('reductions.zip'),RED_ARCHIVE[2])
        for rid,old,lead in [(RED,b.read('outer.lean'),'Split the remaining Erdős 107 orientation cases for '),
                              (INNER,red.read('reduction.lean'),'Split the remaining orientation at ')]:
            path='reductions/'+rid+'.lean';target=rid.rsplit('.',1)[0]
            before=('-- Reduction '+rid+' of step '+target+'\n').encode()
            after=('/-! '+lead+target+'. -/\n').encode();assert old.count(before)==1
            new=(normalized/path).read_bytes();assert old.replace(before,after)==new
            rows[path]=dict(old_sha256=sha(old),new_sha256=sha(new),new_blob=blob(new),
                            changed_lines=[old[:old.index(before)].count(b'\n')+1],kind='module documentation')
        for label,(case,_,_,digest) in LEAVES.items():
            p='proofs/'+case+'.lean';z=read_zip(b.read(label+'.zip'),digest)
            old=z.read('submission.lean');new=(normalized/p).read_bytes()
            doc=b'/- Finite sixteen-point certificate,'
            suffix=b'by_cases b : (W93Proof.opp v) % 2 = 1 <;> simp_all <;> omega\n'
            assert old.count(doc)==old.count(suffix)==1
            assert old.replace(doc,doc.replace(b'/- ',b'/-! ')).replace(suffix,suffix.replace(b' <;> omega',b''))==new
            l=old[:old.index(suffix)].count(b'\n')+1
            warnings=tree['checked'][case]['warnings']
            assert any(re.search(fr':{l}:\d+: warning: this tactic is never executed',w) for w in warnings)
            assert any(re.search(fr':{l}:\d+: warning: Unused tactic linter: `omega` does nothing',w) for w in warnings)
            rows[p]=dict(old_sha256=sha(old),new_sha256=sha(new),new_blob=blob(new),
                         changed_lines=[old[:old.index(doc)].count(b'\n')+1,l],
                         kind='module documentation and single unreachable tactic reported twice by Lean')
        return dict(scope='Byte comparison against the original stock-accepted seven-file dependency tree. Zero changes to statements, geometric data, RUP traces, or the case composition. Normalized checker verdicts are recorded separately.',files=rows)

if __name__=='__main__':
    c=argparse.ArgumentParser();c.add_argument('archive',type=Path);c.add_argument('source_root',type=Path)
    args=c.parse_args();print(json.dumps(compare(args.archive,args.source_root),indent=2))
