"""Seal reusable checked root steps and preserve the exact source of every numerical derivation."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import shutil
import tarfile


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('build',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('index',type=int)
    a=p.parse_args()
    out=a.out;objects=out/'objects';objects.mkdir(parents=True,exist_ok=True)
    source=out/f'descending-source-range-{a.index}.tar.xz'
    manifest={}
    with tarfile.open(source,'w:xz',preset=1) as archive:
        for f in sorted(a.build.glob('*.lean')):
            manifest[f.name]=hashlib.sha256(f.read_bytes()).hexdigest()
            archive.add(f,'lean/'+f.name,recursive=False)
    if not manifest:raise ValueError('empty Lean source packet')
    roots=sorted(int(m[1]) for name in manifest if (m:=re.fullmatch(r'DescentStep(\d+)\.lean',name)))
    if not roots:raise ValueError('no checked end theorems')
    for r in roots:
        for name in (f'DescentStep{r}',f'DescentLight{r}'):
            if not (a.build/(name+'.olean')).is_file():raise ValueError('missing checked module '+name)
            for f in a.build.glob(name+'.olean*'):shutil.copyfile(f,objects/f.name)
        log=a.build/f'DescentStep{r}.log'
        if not log.is_file() or 'depends on axioms:' not in log.read_text():
            raise ValueError('missing kernel receipt '+str(r))
        shutil.copyfile(log,objects/log.name)
    packet={'range':a.index,'roots':roots,'source_sha256':manifest,
            'archive_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'toolchain':'leanprover/lean4:v4.33.1'}
    (out/f'descending-manifest-{a.index}.json').write_text(json.dumps(packet,indent=2)+'\n')
    print(len(roots),'checked numerical root steps;',len(manifest),'exact Lean sources')


if __name__=='__main__':main()
