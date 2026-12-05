"""Split the unchanged complete source into kernel-checked numeric and canonical semantic modules."""
import argparse,hashlib,json,re
from pathlib import Path
def digest(b):return hashlib.sha256(b).hexdigest()
def split(source,out):
    src=source.read_text();out.mkdir(exist_ok=True,parents=True)
    nr=src.index('namespace W93Rup');se=src.index('namespace W93Sem');ng=src.index('namespace W93Geom')
    core_end=src.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef pal0')
    number_end=src.index('end W93Proof',core_end)+len('end W93Proof')
    matches=list(re.finditer(r'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef pal(\d+) : PLift \(Slice (\d+) (\d+)\) := [^\n]*\n',src[core_end:number_end]))
    assert len(matches)==77 and [int(m[1]) for m in matches]==list(range(77))
    files={}
    def write(name,txt):
        data=txt.encode();(out/name).write_bytes(data);files[name]=digest(data)
    write('W138Numeric.lean','import Lean\n'+src[nr:core_end]+'end W93Proof\n')
    for n,m in enumerate(matches):
        write(f'W138Group{n}.lean','import W138Numeric\nnamespace W93Proof\n'+m[0]+f'#print axioms pal{n}\nend W93Proof\n')
    post=src[core_end+matches[-1].end():number_end]
    assert 'theorem unsat ' in post and 'def pal' not in post
    agg=''.join(f'import W138Group{i}\n' for i in range(77))+'namespace W93Proof\n'+post+'\n#print axioms W93Proof.unsat\n'
    write('W138Aggregated.lean',agg)
    pre=src[:src.index('/-')];assert pre.splitlines()[0].startswith('import OMAReductions.')
    write('W138Exact.lean',pre+'import W138Aggregated\n'+src[se:nr]+src[ng:]+'\n#print axioms OMA.solution\n')
    manifest={'original_bytes':source.stat().st_size,'original_sha256':digest(source.read_bytes()),'numeric_ranges':[[int(m[2]),int(m[3])] for m in matches],'file_sha256':files}
    (out/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print('preserved 77 consecutive numeric intervals and one exact OMA.solution',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('source',type=Path);p.add_argument('out',type=Path)
    a=p.parse_args();split(a.source,a.out)
