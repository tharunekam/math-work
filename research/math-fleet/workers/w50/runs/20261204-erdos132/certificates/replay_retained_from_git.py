"""Replay the 111 retained-root proof from ordinary Lean source in the Git evidence packet."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import tarfile
from zipfile import ZipFile

from bind_archived_numeric import bind
from bind_retained_six import aggregate
from check_compiled_sources import compile_files
from emit_direct_range import emit


RANGES=[(5359,5376),(5377,5395),(5396,5414),(5415,5433),(5434,5451),(5452,5469)]
MODULE=re.compile(r'[A-Z][A-Za-z0-9]*')
IMPORT=re.compile(r'^(?:public )?import ([A-Z][A-Za-z0-9]*)$',re.M)
SUPPORT_SHA='b964e00fbc8caede44927d4860e6dd264eca907c5293019d0b71452d72a23ab7'


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def write_ordinary(directory, name, data, expected):
    if not MODULE.fullmatch(Path(name).stem) or name!=Path(name).stem+'.lean':
        raise ValueError('invalid ordinary module filename: '+name)
    if hashlib.sha256(data).hexdigest()!=expected:
        raise ValueError('original source digest mismatch: '+name)
    (directory/name).write_bytes(data)


def restore_support(archives, work):
    target=work/'support-source';target.mkdir(exist_ok=True)
    packet=archives/'original-retained-support.tar.xz'
    if sha(packet)!=SUPPORT_SHA:raise ValueError('incorrect shared original support archive')
    with tarfile.open(packet,'r:xz') as tf:
        info=json.load(tf.extractfile('retained-support-source.json'))
        if info['sources']!=305 or set(info['topological_order'])!={Path(n).stem for n in info['sha256']}:
            raise ValueError('incomplete shared support')
        for name,checked in info['sha256'].items():
            write_ordinary(target,name,tf.extractfile('source/'+name).read(),checked)
    return target,info


def restore_numeric(archives, work, artifact):
    first,last=artifact['first'],artifact['last']
    name=f'retained-{first}-{last}-original.zip';z=archives/name
    if not z.is_file():
        parts=sorted(archives.glob(name+'.part-*'),key=lambda x:int(x.name.rsplit('-',1)[1]))
        if not parts:raise ValueError('missing original ZIP '+name)
        z=work/name
        with z.open('wb') as dest:
            for p in parts:
                with p.open('rb') as piece:shutil.copyfileobj(piece,dest)
    if sha(z)!=artifact['digest']:raise ValueError('incorrect arithmetic archive '+name)
    out=work/f'numeric-source-{first}';out.mkdir(exist_ok=True)
    with ZipFile(z) as archive:
        members={Path(p).name:p for p in archive.namelist() if not p.endswith('/')}
        if len(members)!=sum(not p.endswith('/') for p in archive.namelist()):
            raise ValueError('ambiguous numerical ZIP paths')
        receipt=json.loads(archive.read(members['sources.json']))
        if (receipt['first'],receipt['last'])!=(first,last):raise ValueError('unexpected numerical interval')
        for filename,expected in receipt['source_sha256'].items():
            write_ordinary(out,filename,archive.read(members[filename]),expected)
    return out,receipt


def arithmetic_order(source,receipt,shared):
    hashes=receipt['source_sha256']; visited=set();order=[]
    def visit(module,active):
        if module in visited:return
        if module in active:raise ValueError('cyclic numerical import')
        if module+'.lean' not in hashes:
            if module!='Init' and module+'.lean' not in shared:
                raise ValueError('missing source for arithmetic import '+module)
            return
        for dep in IMPORT.findall((source/(module+'.lean')).read_text()):visit(dep,active|{module})
        visited.add(module);order.append(module)
    for r in range(receipt['first'],receipt['last']+1):visit(f'ProjectionNumeric{r}',set())
    return order


def build(lean,source,imports,out,hashes,modules):
    out.mkdir(exist_ok=True)
    for n in modules:
        mark=out/(n+'.checked.json')
        if mark.is_file():
            r=json.loads(mark.read_text()); obj=out/(n+'.olean')
            if (r['exit']==0 and r['source_sha256']==hashes[n+'.lean'] and obj.is_file() and
                    r['object_sha256']==sha(obj) and all((out/(n+x)).is_file() for x in ['.olean.private','.olean.server'])):
                continue
        compile_files(lean,source,imports,out,hashes,[n])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode',choices=['plan','support','interval','aggregate','all'])
    ap.add_argument('work',type=Path);ap.add_argument('--first',type=int)
    ap.add_argument('--archives',type=Path)
    ap.add_argument('--release',type=Path)
    ap.add_argument('--compiler',default=shutil.which('lean') or 'lean')
    a=ap.parse_args();src=Path(__file__).resolve().parent;work=a.work.resolve();work.mkdir(exist_ok=True,parents=True)
    archives=a.archives or src/'archives';release=json.loads((a.release or src/'kept-six-binding-release.json').read_bytes())
    mapped={v['first']:v for v in release['numeric']}
    if sorted((v['first'],v['last']) for v in mapped.values())!=RANGES:raise ValueError('release intervals differ')
    src_support,common=restore_support(archives,work);sup=work/'shared'
    # Each checkpoint belongs to one immutable source/typed-input set.
    import_lock={k:v['digest'] for k,v in sorted(mapped.items())}
    tag=json.dumps({'support':SUPPORT_SHA,'numeric':import_lock},sort_keys=True)
    stamp=work/'immutable-inputs.json'
    if stamp.is_file() and stamp.read_text()!=tag:raise ValueError('work was created with other immutable proof inputs')
    stamp.write_text(tag)
    if a.mode in ['support','all']:
        build(a.compiler,src_support,[],sup,common['sha256'],common['topological_order'])
        if a.mode=='support':return
    pages={}
    for f in src_support.glob('JoinPage*.lean'):
        number=int(f.stem.removeprefix('JoinPage'))
        for r in re.findall(r'@\[expose\] def d(\d+) : Data :=',f.read_text()):
            if int(r) in pages:raise ValueError('duplicate terminal root in original support')
            pages[int(r)]=number
    if not set(range(5359,5470))<=set(pages):raise ValueError('retained roots missing from restored original terminal pages')
    plans={}
    sealed=[]
    for first,last in RANGES:
        number=work/f'arithmetic-{first}';bound=work/f'bound-{first}'
        sealed.extend([number,bound])
        if a.mode=='aggregate' or (a.mode=='interval' and a.first!=first):continue
        nums,receipt=restore_numeric(archives,work,mapped[first]);order=arithmetic_order(nums,receipt,common['sha256'])
        target=work/f'bound-source-{first}';target.mkdir(exist_ok=True);tag=f'KeptSix{first}To{last}'
        for r in range(first,last+1):bind(r,(nums/f'ProjectionLight{r}.lean').read_text(),pages[r],target)
        info=emit(target,target,tag,list(range(first,last+1)),first,last,4)
        (target/(tag+'-manifest.json')).write_text(json.dumps(info,indent=2)+'\n')
        plans[first]={'numerical_original_files':len(receipt['source_sha256']),'required_numerical_modules':len(order),
                      'roots':info['roots'],'bound_order':info['order'],'source_sha256':info['source_sha256']}
        if a.mode not in ['interval','all']:continue
        build(a.compiler,nums,[sup],number,receipt['source_sha256'],order)
        build(a.compiler,target,[sup,number],bound,info['source_sha256'],info['order'])
    if a.mode=='interval' and a.first not in mapped:raise ValueError('select a retained interval by its initial id')
    if plans:
        (work/('source-plan.json' if a.mode!='interval' else f'source-plan-{a.first}.json')).write_text(json.dumps(plans,indent=2)+'\n')
    if a.mode in ['aggregate','all']:
        out=work/'classification';out.mkdir(exist_ok=True)
        if shutil.which('lean')!=shutil.which(a.compiler):
            raise ValueError('the final checker must use the same pinned lean executable visible on PATH')
        aggregate(out,[sup]+sealed,RANGES)
        print('111 rooted nine-site classifications proved from ordinary source; exit status 0',flush=True)
    elif a.mode=='plan':
        print('Complete source inventory:',len(common['sha256']),'shared modules,',
              sum(r['numerical_original_files'] for r in plans.values()),'archived numeric sources,',
              sum(r['required_numerical_modules'] for r in plans.values()),'reachable arithmetic modules, and',
              sum(len(r['bound_order']) for r in plans.values()),'bound modules;',flush=True)


if __name__=='__main__':main()
