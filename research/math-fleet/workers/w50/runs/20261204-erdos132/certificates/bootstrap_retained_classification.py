"""Elaborate the universal theorem and re-import it from the six independently graded intervals."""
import argparse, hashlib, json, os, shutil
from pathlib import Path
from check_compiled_sources import compile_files
from restore_retained_verified_group_release import restore

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    p.add_argument('--compiler',default=shutil.which('lean') or 'lean')
    args=p.parse_args()
    root=Path(__file__).resolve().parent
    output=args.output.resolve()
    output.mkdir(exist_ok=True,parents=True)
    src=output/'source'
    src.mkdir(exist_ok=True)
    imports=output/'imports'
    checked=restore(root,imports,'intervals')
    result={}
    for name,expected in [('RetainedSixClassification','acbc3890959a2d19766b64cb4519c3d2f07e67aeb5b1783b435ead3cce29d5d1'),('RetainedSixIsolated','0a6c1f85b343caf152a7e79d3d05b8ef6f59ef09f0f34798b4984eeb2901f283')]:
        source=src/(name+'.lean')
        shutil.copyfile(root/'aggregate-source'/source.name,source)
        if digest(source)!=expected:raise ValueError('ordinary source mismatch '+name)
        compile_files(args.compiler,src,[imports],imports,{source.name:expected},[name])
        result[name]=json.loads((imports/(name+'.checked.json')).read_text())
        for ext in ['.olean','.olean.private','.olean.server']:
            checked[name+ext]=digest(imports/(name+ext))
    with (output/'kernel-and-compiled-closure.json').open('w') as target:
        json.dump(dict(roots=list(range(5359,5470)),grades=result,imports=checked),target,indent=2)
    print('Universal theorem and its isolated re-import passed for every retained root; exit status 0',flush=True)

if __name__=='__main__':main()
