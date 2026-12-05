"""Compile a shard or its aggregate with pinned Lean and audit each transcript."""
import argparse
import hashlib
import os
import shutil
import subprocess
import sys
from pathlib import Path


CORE = ['CoverageCore','CoverageRows','CoverageCatalogue','TriangleJoin','TriangleZip',
        'ProfileMask','ProfileGraph','ProfileRules','ReducedExcluded','TriangleOutcomes',
        'JoinCatalogueCore','JoinRootSupport']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('--shard',type=int)
    parser.add_argument('--page',type=int)
    parser.add_argument('--shards',type=int,default=12)
    parser.add_argument('--lean',default='lean')
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    out = args.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(out)
    version = subprocess.check_output([args.lean,'--version'],text=True).strip()
    if 'version 4.33.1,' not in version:
        raise SystemExit(f'Unexpected toolchain {version}')
    print(version,flush=True)
    check = base.parent/'checks'/'audit_lean_log.py'
    def compile_module(name):
        source = out/f'{name}.lean'
        print(hashlib.sha256(source.read_bytes()).hexdigest(),source.name,flush=True)
        cmd = [args.lean,'-j1','-o',f'{name}.olean',source.name]
        print('+',' '.join(cmd),flush=True)
        r = subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(r.stdout,end='',flush=True)
        if r.returncode:
            raise SystemExit(r.returncode)
        transcript = out/f'{name}.log'
        transcript.write_text(r.stdout)
        subprocess.run([sys.executable,str(check),str(source),str(transcript)],check=True)
    for name in CORE:
        shutil.copyfile(base/f'{name}.lean',out/f'{name}.lean')
        compile_module(name)
    generate = [sys.executable,str(base/'emit_join_catalogue.py'),str(base/'reduced-sp.tsv.xz'),
                str(base/'triangle-witnesses.xz'),str(out),'--shards',str(args.shards)]
    if args.shard is not None:
        generate.extend(['--index',str(args.shard)])
    if args.page is not None:
        generate.extend(['--page',str(args.page)])
    subprocess.run(generate,check=True)
    if args.page is not None:
        compile_module(f'JoinPage{args.page}')
    elif args.shard is None:
        compile_module('JoinAll')
    else:
        pages = sorted(out.glob('JoinPage*.lean'),key=lambda p:int(p.stem[8:]))
        if not pages:
            raise SystemExit('No pages in shard')
        for page in pages:
            compile_module(page.stem)
        compile_module(f'JoinShard{args.shard}')
    print('exit status 0',flush=True)


if __name__ == '__main__':
    main()
