"""Bind verified numerical, geometric and terminal data for every retained six-site root."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from check_compiled_sources import compile_files
from prepare_kept_support import restore


def numerical(artifact, destination, work, sources):
    path=work/'numeric.zip'
    with path.open('wb') as f:
        subprocess.run(['gh','api',f"repos/tharunekam/math-work/actions/artifacts/{artifact['id']}/zip"],stdout=f,check=True)
    with path.open('rb') as f:
        if hashlib.file_digest(f,'sha256').hexdigest()!=artifact['digest']:
            raise ValueError('incorrect original numerical ZIP digest')
    ordinary=re.compile(r'[A-Z][A-Za-z0-9]*\.(?:lean|olean(?:\.(?:private|server))?)')
    seen=set()
    with ZipFile(path) as archive:
        for item in archive.namelist():
            name=Path(item).name
            if not sources and not re.fullmatch(r'[A-Z][A-Za-z0-9]*\.olean(?:\.(?:private|server))?',name):
                continue
            if not ordinary.fullmatch(name) and name not in ('sources.json','complete-kernel.log'):
                continue
            if name in seen:
                raise ValueError('ambiguous ZIP member '+name)
            seen.add(name)
            (destination/name).write_bytes(archive.read(item))
    path.unlink()


def aggregate(output, imports, ranges):
    ns='Erdos132.Coverage.RetainedSixClassification'
    lines=['module']+[f'public import KeptSix{a}To{b}Interval' for a,b in ranges]+['public section',
        f'namespace {ns}','open Erdos132.Coverage.Catalogue',
        'theorem classify (i : Id) (lower : 5359 ≤ i.val) (upper : i.val ≤ 5469)',
        '    (six : sites i = 6) (live : ReducedExcluded.excluded i = false) (t : TriangleJoin.Triple) :',
        '    ProjectionFinish.Classified (ProjectionFinish.ambient (codes i) t) := by']
    for first,last in ranges[:-1]:
        lines.extend([f'  by_cases edge{last} : i.val ≤ {last}',
            f'  · exact KeptSix{first}To{last}.classify i (by omega) edge{last} six live t'])
    first,last=ranges[-1]
    lines.extend([f'  exact KeptSix{first}To{last}.classify i (by omega) upper six live t',
        f'end {ns}',f'#print axioms {ns}.classify'])
    file=output/'RetainedSixClassification.lean'
    file.write_text('\n'.join(lines)+'\n')
    compile_files(shutil.which('lean'),output,imports,output,{file.name:hashlib.sha256(file.read_bytes()).hexdigest()},[file.stem])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['chunk','aggregate'])
    parser.add_argument('release',type=Path)
    parser.add_argument('work',type=Path)
    parser.add_argument('--first',type=int)
    parser.add_argument('--bound-input',type=Path)
    opt=parser.parse_args()
    src=Path(__file__).resolve().parent
    data=json.loads(opt.release.read_text())
    batches=sorted(data['numeric'],key=lambda x:x['first'])
    ranges=[(a['first'],a['last']) for a in batches]
    covered=[r for a,b in ranges for r in range(a,b+1)]
    if covered!=list(range(5359,5470)) or len(data['support'])!=5:
        raise ValueError('the release does not cover exactly the 111 retained roots')
    work=opt.work.resolve()
    support=work/'support'
    numeric=work/'numeric'
    output=work/'checked'
    for folder in [work,support,numeric,output]:
        folder.mkdir(exist_ok=True,parents=True)
    with TemporaryDirectory() as temp:
        temp=Path(temp)
        for a in data['support']:
            restore(a,support,temp)
        if opt.mode=='aggregate':
            if not opt.bound_input:
                parser.error('aggregate requires all sealed interval shards')
            for a in batches:
                numerical(a,numeric,temp,False)
            aggregate(output,[opt.bound_input.resolve(),numeric,support],ranges)
            return
        a=next(x for x in batches if x['first']==opt.first)
        first,last=a['first'],a['last']
        tag=f'KeptSix{first}To{last}'
        numerical(a,numeric,temp,True)
    receipt=json.loads((numeric/'sources.json').read_text())
    if (receipt['first'],receipt['last'])!=(first,last):
        raise ValueError('numeric artifact endpoints differ from the release')
    raw=(numeric/'complete-kernel.log').read_text()
    for r in range(first,last+1):
        for prop in ('singles','pairs'):
            if f"ProjectionNumeric.R{r}.{prop}' depends on axioms:" not in raw:
                raise ValueError('missing initial arithmetic theorem')
    for n,h in receipt['source_sha256'].items():
        if not re.fullmatch(r'[A-Za-z][A-Za-z0-9]*\.lean',n) or hashlib.sha256((numeric/n).read_bytes()).hexdigest()!=h:
            raise ValueError('numeric source digest mismatch')
    def run(script,*args):
        subprocess.run([sys.executable,str(src/(script+'.py')),*map(str,args)],check=True)
    bound=work/'bound'
    merged=work/'ordinary'
    run('bind_archived_numeric',numeric/'sources.json',numeric,bound)
    run('emit_direct_range',bound,merged,tag,'--first',first,'--last',last,'--chunk',4)
    index=json.loads((merged/(tag+'-manifest.json')).read_text())
    if index['roots']!=list(range(first,last+1)):
        raise ValueError('the emitted interval omitted one or more roots')
    compile_files(shutil.which('lean'),merged,[numeric,support],output,index['source_sha256'],index['order'])
    for f in merged.iterdir():
        if f.is_file():
            shutil.copy2(f,output/f.name)
    print(last-first+1,'unconditional root classifications and the inclusive interval; exit status 0',flush=True)


if __name__=='__main__':
    main()
