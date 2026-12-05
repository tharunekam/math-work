"""Replay a shard of normalized obstruction masks or combine all checked shards."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

CORE = ['CoverageCore','CoverageRows','CoverageCatalogue','ProfileMask','ProfileGraph',
        'ProfileRules','ReducedExcluded','ProfileOrbit','ProjectionCell','ProjectionGroup']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('--shard',type=int)
    parser.add_argument('--page',type=int)
    parser.add_argument('--shards',type=int,default=8)
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    out = args.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(out)
    version = subprocess.check_output(['lean','--version'],text=True).strip()
    if 'version 4.33.1,' not in version:raise SystemExit(version)
    print(version,flush=True)
    def compile_one(name):
        source = out/f'{name}.lean'
        print(hashlib.sha256(source.read_bytes()).hexdigest(),source.name,flush=True)
        cmd=['lean','-j1','-o',f'{name}.olean',source.name]
        print('+',' '.join(cmd),flush=True)
        r = subprocess.run(cmd,env=env,cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(r.stdout,end='',flush=True)
        if r.returncode:raise SystemExit(r.returncode)
        log=out/f'{name}.log'
        log.write_text(r.stdout)
        subprocess.run([sys.executable,str(base.parent/'checks'/'audit_lean_log.py'),str(source),str(log)],check=True)
    for name in CORE:
        shutil.copyfile(base/f'{name}.lean',out/f'{name}.lean')
        compile_one(name)
    generate=[sys.executable,str(base/'emit_projection_cells.py'),str(base/'canonical-projection-cells.tsv.xz'),
              str(out),'--shards',str(args.shards)]
    if args.shard is not None:generate.extend(['--index',str(args.shard)])
    if args.page is not None:generate.extend(['--page',str(args.page)])
    subprocess.run(generate,check=True)
    if args.page is not None:compile_one(f'ProjectionPage{args.page}')
    elif args.shard is not None:
        pages=sorted(out.glob('ProjectionPage*.lean'),key=lambda p:int(p.stem[len('ProjectionPage'):]))
        if not pages:raise SystemExit('No mask pages in shard')
        for p in pages:compile_one(p.stem)
        compile_one(f'ProjectionShard{args.shard}')
    else:compile_one('ProjectionAll')
    print('exit status 0',flush=True)


if __name__=='__main__':main()
