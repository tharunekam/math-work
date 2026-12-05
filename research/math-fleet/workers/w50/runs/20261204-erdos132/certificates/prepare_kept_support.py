"""Assemble the verified geometric and terminal pages for the 111 retained six-site roots."""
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


def restore(meta,out,work):
    archive=work/f"artifact-{meta['id']}.zip"
    with archive.open('wb') as dest:
        subprocess.run(['gh','api',f"repos/tharunekam/math-work/actions/artifacts/{meta['id']}/zip"],stdout=dest,check=True)
    with archive.open('rb') as f:
        if hashlib.file_digest(f,'sha256').hexdigest()!=meta['digest']:
            raise ValueError('artifact SHA-256 mismatch '+str(meta['id']))
    allowed=set(meta.get('names',[]))
    found=set()
    with ZipFile(archive) as z:
        for n in z.namelist():
            m=re.fullmatch(r'([A-Za-z][A-Za-z0-9]*)\.olean(?:\.(?:private|server))?',n)
            if not m or (allowed and m[1] not in allowed):
                continue
            payload=z.read(n);target=out/n
            if target.exists() and target.read_bytes()!=payload:
                raise ValueError('nonidentical duplicate compiled input '+n)
            target.write_bytes(payload)
            if n==m[1]+'.olean':
                found.add(m[1])
    if (allowed and found!=allowed) or not found:
        raise ValueError('missing compiled modules '+str(allowed-found))
    archive.unlink()
    print('artifact',meta['id'],meta['digest'],'restored',len(found),'compiled Lean modules',flush=True)


def optional_shard(meta,kind):
    # An original shard may finish between snapshotting the manifest and starting this job.
    spec=meta['runs']['geometry' if kind=='geometry' else 'joins']
    number=7 if kind=='geometry' else 11
    endpoint=f"repos/tharunekam/math-work/actions/runs/{spec['run']}"
    info=json.loads(subprocess.check_output(['gh','api',endpoint],text=True))
    if info['head_sha']!=spec['head']:
        raise ValueError('unexpected original source commit')
    jobs=json.loads(subprocess.check_output(['gh','api',endpoint+'/jobs?per_page=100'],text=True))['jobs']
    if not any(j['name']==f'shard ({number})' and j['conclusion']=='success' for j in jobs):
        return None
    name=('w50-mask-shard-' if kind=='geometry' else 'w50-join-shard-')+str(number)
    entries=json.loads(subprocess.check_output(['gh','api',endpoint+'/artifacts?name='+name],text=True))['artifacts']
    entry=next((x for x in entries if x['name']==name and not x['expired']),None)
    if entry is None:
        return None
    return {'id':entry['id'],'digest':entry['digest'].removeprefix('sha256:')}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['fixed','fallback'])
    p.add_argument('out',type=Path)
    p.add_argument('--index',type=int,choices=range(4))
    a=p.parse_args()
    src=Path(__file__).resolve().parent
    meta=json.loads((src/'kept-six-support.json').read_text())
    out=a.out.resolve();out.mkdir(exist_ok=True,parents=True)
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        if a.mode=='fixed':
            restore(meta['numeric'],out,work)
            for piece in meta['fixed']:
                restore(piece,out,work)
            fixed={'JoinRootSupport.lean':'6a79156959617ace7f3a8dd9af58abfa616c682d033a0b3ba17f95e0a3f15dae',
                   'ProjectionDirectRange.lean':'f672be8628abd1e0a12beb52b3a4793e98b78e167e7b7d967ecfb093055cc6ba'}
            compile_files(shutil.which('lean'),src,[out],out,fixed,['JoinRootSupport','ProjectionDirectRange'])
            return
        if a.index is None:
            p.error('fallback requires --index')
        modules=meta['fallback'][a.index::4]
        support=work/'support';support.mkdir()
        restore(meta['numeric'],support,work)
        generated=work/'generated';generated.mkdir()
        for kind,stem in [('geometry','ProjectionPage'),('terminal','JoinPage')]:
            needed=[n for n in modules if n.startswith(stem)]
            if not needed:
                continue
            original=optional_shard(meta,kind)
            if original:
                restore({**original,'names':needed},out,work)
                continue
            for name in needed:
                pg=int(name[len(stem):])
                if kind=='geometry':
                    cmd=['emit_projection_cells.py',src/'canonical-projection-cells.tsv.xz',generated,'--shards','8','--page',str(pg)]
                else:
                    cmd=['emit_join_catalogue.py',src/'reduced-sp.tsv.xz',src/'triangle-witnesses.xz',generated,'--shards','12','--page',str(pg)]
                subprocess.run([sys.executable,str(src/cmd[0]),*map(str,cmd[1:])],check=True)
                compile_files(shutil.which('lean'),generated,[support],out,meta['page_source_sha256'],[name])
                shutil.copy2(generated/(name+'.lean'),out/(name+'.lean'))
        if any(not (out/(name+'.olean')).is_file() for name in modules):
            raise ValueError('one of the required remaining page modules is missing')
        print('verified',len(modules),'previously outstanding pages; exit status 0')


if __name__=='__main__':
    main()
