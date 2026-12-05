"""Recreate the 20.96 MB selected old-site subset table from compact checked inputs."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import shutil
import subprocess


def digest(path):
    with path.open('rb') as stream:return hashlib.file_digest(stream,'sha256').hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    args=p.parse_args()
    root=Path(__file__).resolve().parent
    work=args.output.resolve();work.mkdir(parents=True,exist_ok=True)
    for name,packed in [('selected.tsv','selected-projection-masks.tsv.xz'),('sp.tsv','reduced-sp.tsv.xz')]:
        with lzma.open(root/packed,'rb') as source,(work/name).open('wb') as dest:shutil.copyfileobj(source,dest)
    ids=json.loads((root/'relaxed-nine-selected.json').read_text())['chosen_ids']
    (work/'chosen.txt').write_text(''.join(f'{i}\n' for i in sorted(ids)))
    compiler=shutil.which('g++') or shutil.which('clang++')
    subprocess.run([compiler,'-std=c++17','-O1',str(root/'projected_cover.cpp'),'-o',str(work/'cover')],check=True)
    out=work/'root-projected-sets.tsv'
    cmd=[str(work/'cover'),str(root/'models.tsv'),str(work/'chosen.txt'),str(work/'sp.tsv'),str(work/'selected.tsv'),str(out)]
    print('+',' '.join(cmd),flush=True)
    subprocess.run(cmd,check=True)
    actual=digest(out)
    print(actual,out.name)
    if actual!='0cef460267183c3c2842ddc3092b53fd6eae46a04ce2afbf2c866dd8fd2928ec':
        raise SystemExit('inexact covering certificate')
    with out.open('rb') as src,lzma.open(work/(out.name+'.xz'),'wb',preset=3) as dst:shutil.copyfileobj(src,dst)
    print('exit status 0')


if __name__=='__main__':main()
