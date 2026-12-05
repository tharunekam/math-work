"""Replay the 33 rational suffix certificates using the checked adjacent-window bank."""
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'halves'))
sys.path.insert(0,str(HERE.parent/'extrema'))
from check import BASE, COMPILER, PIN, audit, kernel
from packed import ROOT, OPEN, OPTIONS, atoms, code, entries, key
from suffix_anchors import footprint,valid

def render(out):
    path=HERE/'sparse22-sample.jsonl.gz'
    rows=[json.loads(s) for s in gzip.decompress(path.read_bytes()).splitlines()]
    summary=json.loads((HERE/'sparse22-sample.json').read_bytes())
    assert hashlib.sha256(path.read_bytes()).hexdigest()==summary['sample_sha256']
    assert len(rows)==summary['source_masks'] and len({r['anchor'] for r in rows})==len(rows)
    keys=set()
    for r in rows:
        assert r['source'].bit_count()==22 and r['anchor'] & r['source']==r['anchor']
        assert valid(r['anchor'],footprint(r['tree'],18))
        keys.update(entries(r['tree']))
    known={}
    source={}
    pattern=r"def (AdjacentPackedA\d+) : Row 90 bounds :=\s*⟨⟨(\d+),(\d+),(\d+),(\d+),1⟩"
    for p in out.glob('AdjacentPackedAtoms*.lean'):
        for match in re.finditer(pattern,p.read_text()):
            coord=tuple(map(int,match.groups()[1:]))
            known[coord]=match[1]
            source[coord]=p.stem
    assert len(known)==950
    new,pages=atoms(keys-known.keys(),out,'SuffixShared')
    names=[]
    for i,r in enumerate(rows):
        name=f'SuffixAnchor{i:02}'
        anchor=r['anchor'];height=anchor.bit_count();limit=height+18
        needs=entries(r['tree'])
        body=['import SparseSuffix']+['import '+n for n in sorted({source[k] for k in needs if k in source})]
        if any(k in new for k in needs):
            body+=['import '+n for n in pages]
        body+=['','namespace '+ROOT+'.'+name,OPEN,
               'open Erdos142Interval90.CatalogueCNF Erdos142Interval90.SparseSuffix',*OPTIONS,'']
        ids=known|new
        serial=0
        def visit(tree,y,n):
            nonlocal serial
            if tree[0]=='s':
                _,j,on,off=tree
                l=visit(on,f'({j} :: {y})',n)
                r=visit(off,y,f'({j} :: {n})')
                proof=f'branch_split {j} {l} {r}'
            else:
                _,den,terms=tree
                z=sum(code(key(t))*t[4] for t in terms)
                terms_text=','.join(f'(Atoms.{ids[key(t)]},{t[4]})' for t in terms)
                proof=f'DigitCover.checked (d := {den}) (z := {z}) [{terms_text}] (by decide +kernel)'
            label=f'step{serial:03}';serial+=1
            body.extend([f'private theorem {label} : ConditionalBranch bounds 90 {limit} {y} {n} :=','  '+proof,''])
            return label
        root=visit(r['tree'],f'(sites {anchor} true)',f'(sites {anchor} false)')
        body.extend([f'theorem suffix {{s : Nat → Bool}} (free : Free s 90) (inc : Contains s 45 {anchor}) :',
                     '    count s 45 45 ≤ 18 :=',
                     f'  suffix_of_branch (height:={height}) (by decide +kernel) {root} free inc',
                     '#print axioms suffix','end '+ROOT+'.'+name,''])
        (out/(name+'.lean')).write_text('\n'.join(body));names.append(name)
    return names,pages,dict(required_windows=len(keys),reused_windows=len(keys&known.keys()),fresh_windows=len(new),
                            sample=summary)

def main(prior,out):
    version=subprocess.check_output(['lean','+'+PIN,'--version'],text=True).strip()
    assert COMPILER in version
    base=json.loads((out/'plan.json').read_bytes())
    assert base['worker']=='fc105956bbf4a0a863ba88fad6ab32f2a39f6081'
    sources=[('WindowBound90',*BASE['WindowBound90']),
             ('EndpointReduction','EndpointReduction.lean','8b4a9f53d32faa50ff881fcb58d35bc3b971a08d'),
             ('IntervalMonotone','IntervalMonotone.lean','0b9c300690d11d293cd8675eb836c66df7515be0')]
    for nm,rel,sha in sources:
        raw=(prior/rel).read_bytes()
        assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==sha
        (out/(nm+'.lean')).write_bytes(raw);kernel(out,nm)
    for nm,p in [('CatalogueCNF',HERE.parent/'lean/CatalogueCNF.lean'),('SparseSuffix',HERE/'SparseSuffix.lean')]:
        shutil.copyfile(p,out/(nm+'.lean'));kernel(out,nm)
    names,pages,result=render(out)
    for stage in (pages,names):
        with ThreadPoolExecutor(2) as pool:list(pool.map(lambda n:kernel(out,n),stage))
    decl=[('SparseSuffix','Erdos142Interval90.SparseSuffix.suffix_of_branch')]
    decl.extend((n,ROOT+'.'+n+'.suffix') for n in names)
    result.update(compiler=version,worker=os.environ['GITHUB_SHA'],exit_status=0,
                  modules=names+pages,axioms=audit(out,'AuditSparseSuffix',decl),
                  generated_sha256={n:hashlib.sha256((out/(n+'.lean')).read_bytes()).hexdigest() for n in names+pages})
    (out/'suffix-receipt.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':main(*(Path(s).resolve() for s in sys.argv[1:]))
