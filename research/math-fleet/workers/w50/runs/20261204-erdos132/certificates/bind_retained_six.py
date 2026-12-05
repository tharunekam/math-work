"""Bind verified numerical, geometric and terminal data for every retained six-site root."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from check_compiled_sources import compile_files
from prepare_kept_support import restore


def numerical(artifact, destination, work, sources, keep_original=None):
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
    if keep_original is not None:
        keep_original.mkdir(parents=True,exist_ok=True)
        out=keep_original/(f"arithmetic-{artifact['first']}-{artifact['last']}.zip")
        shutil.copyfile(path,out)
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


def archive_dependencies(work, checked, bound, support, numeric, batches, release, extras=None):
    """Make one importable object bundle and audit it in a clean LEAN_PATH."""
    objects=checked/'imports'
    objects.mkdir()
    written={}
    pattern=re.compile(r'([A-Z][A-Za-z0-9]*)\.olean(?:\.(?:private|server))?')
    for directory in [support,numeric,bound,checked]+([extras] if extras else []):
        for file in directory.iterdir():
            if not file.is_file() or not pattern.fullmatch(file.name):
                continue
            b=file.read_bytes()
            digest=hashlib.sha256(b).hexdigest()
            if file.name in written:
                if written[file.name]['sha256']!=digest:
                    raise ValueError('incompatible transitive object '+file.name)
                continue
            (objects/file.name).write_bytes(b)
            written[file.name]={'sha256':digest,'bytes':len(b)}
    private_records=[]
    if extras is not None:
        visited=set()
        for path in sorted(extras.glob('private-*-closure.json')):
            record=json.loads(path.read_text())
            roots=set(range(record['first'],record['last']+1))
            if visited & roots:
                raise ValueError('overlapping private import shards')
            visited |= roots
            for name,h in record['sha256'].items():
                if hashlib.sha256((extras/name).read_bytes()).hexdigest()!=h:
                    raise ValueError('private shard receipt or object hash differs: '+name)
            private_records.append(record)
        if visited!=set(range(5359,5470)):
            raise ValueError('private import shards do not cover all 111 roots')
        (checked/'arithmetic-private-manifests.json').write_text(json.dumps(private_records,indent=2)+'\n')
    if 'RetainedSixClassification.olean' not in written:
        raise ValueError('the final theorem module is not present')
    run=os.environ['GITHUB_RUN_ID']
    entries=json.loads(subprocess.check_output(['gh','api',f'repos/tharunekam/math-work/actions/runs/{run}/artifacts?per_page=100'],text=True))['artifacts']
    expected={f"w50-retained-bound-{b['first']}" for b in batches}
    handles={a['name']:a for a in entries if a['name'] in expected and not a['expired']}
    if set(handles)!=expected:
        raise ValueError('one or more bound interval artifacts are absent')
    interval_records=[]
    for name in sorted(handles):
        art=handles[name]
        target=work/'bound-verify.zip'
        with target.open('wb') as f:
            subprocess.run(['gh','api',f"repos/tharunekam/math-work/actions/artifacts/{art['id']}/zip"],stdout=f,check=True)
        with target.open('rb') as f:
            if hashlib.file_digest(f,'sha256').hexdigest()!=art['digest'].removeprefix('sha256:'):
                raise ValueError('bound interval archive failed SHA-256 verification')
        with ZipFile(target) as archive:
            seen=0
            for n in archive.namelist():
                if not pattern.fullmatch(n):
                    continue
                if hashlib.sha256(archive.read(n)).hexdigest()!=written[n]['sha256']:
                    raise ValueError('aggregate differs from original bound interval '+n)
                seen+=1
            if not seen:
                raise ValueError('empty bound interval archive')
        target.unlink()
        interval_records.append({'name':name,'id':art['id'],'digest':art['digest'],'bytes':art['size_in_bytes']})
    smoke=work/'clean-import-smoke'
    smoke.mkdir()
    name='RetainedSixImportAudit'
    source=smoke/(name+'.lean')
    source.write_text('module\npublic import RetainedSixClassification\npublic section\n'+
        'namespace Erdos132.Coverage.RetainedSixImportAudit\n'+
        'theorem check (i : Catalogue.Id) (lo : 5359 ≤ i.val) (hi : i.val ≤ 5469)\n'+
        '    (six : Catalogue.sites i = 6) (live : ReducedExcluded.excluded i = false)\n'+
        '    (t : TriangleJoin.Triple) : ProjectionFinish.Classified (ProjectionFinish.ambient (Catalogue.codes i) t) :=\n'+
        '  RetainedSixClassification.classify i lo hi six live t\n'+
        'end Erdos132.Coverage.RetainedSixImportAudit\n#print axioms Erdos132.Coverage.RetainedSixImportAudit.check\n')
    compile_files(shutil.which('lean'),smoke,[objects],smoke,{source.name:hashlib.sha256(source.read_bytes()).hexdigest()},[name])
    for suffix in ['.lean','.checked.json','.log']:
        shutil.copy2(smoke/(name+suffix),checked/(name+suffix))
    legacy_name=None
    if extras is not None:
        legacy=work/'clean-legacy-import'
        legacy.mkdir()
        legacy_name='RetainedSixLegacyAudit'
        legacy_source=legacy/(legacy_name+'.lean')
        ordinary=source.read_text().replace('module\npublic import RetainedSixClassification\npublic section\n','import RetainedSixClassification\n')
        legacy_source.write_text(ordinary.replace(name,legacy_name))
        compile_files(shutil.which('lean'),legacy,[objects],legacy,
                      {legacy_source.name:hashlib.sha256(legacy_source.read_bytes()).hexdigest()},[legacy_name])
        for suffix in ['.lean','.checked.json','.log']:
            shutil.copy2(legacy/(legacy_name+suffix),checked/(legacy_name+suffix))
    if extras is not None:
        audit=checked/'private-numerical-receipts'
        audit.mkdir()
        for f in extras.iterdir():
            if f.name.endswith(('.checked.json','.log','-closure.json')):
                shutil.copy2(f,audit/f.name)
    originals=[]
    for a in batches:
        archived=checked/'original-numerical-source-archives'/f"arithmetic-{a['first']}-{a['last']}.zip"
        with archived.open('rb') as f:
            if hashlib.file_digest(f,'sha256').hexdigest()!=a['digest']:
                raise ValueError('complete numerical provenance ZIP differs from its producer')
        with ZipFile(archived) as z:
            members=[name for name in z.namelist() if not name.endswith('/')]
            flat={Path(name).name:name for name in members}
            if len(flat)!=len(members):
                raise ValueError('ambiguous paths in complete numerical archive')
            manifest=json.loads(z.read(flat['sources.json']))
            if (manifest['first'],manifest['last'])!=(a['first'],a['last']):
                raise ValueError('numerical source manifest interval differs from its producer')
            for filename,digest in manifest['source_sha256'].items():
                if not re.fullmatch(r'[A-Za-z][A-Za-z0-9]*\.lean',filename):
                    raise ValueError('invalid ordinary module name in source manifest')
                if hashlib.sha256(z.read(flat[filename])).hexdigest()!=digest:
                    raise ValueError('ordinary numerical source differs from its checked digest')
            checksum=hashlib.sha256(z.read(flat['complete-kernel.log'])).hexdigest()
        originals.append({'first':a['first'],'last':a['last'],'archive':str(archived.relative_to(checked)),
                          'zip_sha256':a['digest'],'source_count':len(manifest['source_sha256']),
                          'complete_kernel_log_sha256':checksum})
    (checked/'binding-release.json').write_text(json.dumps(release,indent=2)+'\n')
    record={'github_run':run,'compiler':subprocess.check_output(['lean','--version'],text=True).strip(),
        'module':'RetainedSixClassification','import_path':'imports','initial_numerical_artifacts':release['numeric'],
        'geometric_and_terminal_support_artifacts':release['support'],'bound_interval_artifacts':interval_records,
        'compiled_objects':dict(sorted(written.items())),'clean_import':name+'.checked.json',
        'traditional_import':legacy_name+'.checked.json' if legacy_name else None,'original_numerical_source_archives':originals}
    (checked/'transitive-objects.json').write_text(json.dumps(record,indent=2)+'\n')
    (checked/'transitive-sha256sums.txt').write_text(''.join(written[n]['sha256']+'  imports/'+n+'\n' for n in sorted(written)))
    srcs=checked/'interval-source'
    srcs.mkdir()
    for leaf in bound.iterdir():
        if leaf.is_file() and (leaf.suffix=='.lean' or leaf.name.endswith('-manifest.json') or leaf.name.endswith('-kernel.log')):
            shutil.copy2(leaf,srcs/leaf.name)
    print(len(written),'ordinary compiled Lean files verified in a clean import-only process; exit status 0',flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['chunk','aggregate','private','window'])
    parser.add_argument('--last',type=int)
    parser.add_argument('--extra-imports',type=Path)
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
    full=data.get('support_mode')=='original-pinned-shards'
    required=21 if full else 5
    if opt.mode=='window':
        allowed={(5359,5376),(5377,5395),(5396,5414),(5415,5433),(5434,5451),(5452,5469)}
        if len(ranges)!=1 or tuple(ranges[0]) not in allowed or len(data['support'])!=21 or not full:
            raise ValueError('the released numerical window and its complete original support are required')
        opt.first=ranges[0][0]
    elif covered!=list(range(5359,5470)) or len(data['support'])!=required:
        raise ValueError('the release does not cover exactly the 111 retained roots and their support')
    work=opt.work.resolve()
    support=work/'support'
    numeric=work/'numeric'
    output=work/'checked'
    for folder in [work,support,numeric,output]:
        folder.mkdir(exist_ok=True,parents=True)
    with TemporaryDirectory() as temp:
        temp=Path(temp)
        if opt.mode=='private':
            a=next(b for b in batches if b['first']<=opt.first<=opt.last<=b['last'])
            numerical(a,numeric,temp,True)
            original=next(b for b in data['support'] if b.get('mode')=='support')
            restore(original,support,temp)
            subprocess.run([sys.executable,str(src/'restore_private_numerical.py'),str(opt.first),str(opt.last),
                            str(numeric),str(support),str(output)],check=True)
            return
        for a in data['support']:
            restore(a,support,temp)
        if full:
            if any(not (support/(name+'.olean')).is_file() for name in data['required_pages']):
                raise ValueError('an original geometric or terminal import is missing')
            needed={'JoinRootSupport.lean':'6a79156959617ace7f3a8dd9af58abfa616c682d033a0b3ba17f95e0a3f15dae',
                    'ProjectionDirectRange.lean':data['window_source_sha256']}
            compile_files(shutil.which('lean'),src,[support],support,needed,['JoinRootSupport','ProjectionDirectRange'])
        if opt.mode=='aggregate':
            if not opt.bound_input:
                parser.error('aggregate requires all sealed interval shards')
            for a in batches:
                numerical(a,numeric,temp,False,output/'original-numerical-source-archives')
            aggregate(output,[opt.bound_input.resolve(),numeric,support],ranges)
            archive_dependencies(work,output,opt.bound_input.resolve(),support,numeric,batches,data,
                                 opt.extra_imports.resolve() if opt.extra_imports else None)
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
