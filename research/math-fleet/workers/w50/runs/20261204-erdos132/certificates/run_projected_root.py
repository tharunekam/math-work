"""Run the pinned geometric and numerical proof for a bounded range of roots."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

from emit_projection_aggregate import layout

CORE = ['CoverageCore','CoverageRows','CoverageCatalogue','TriangleJoin','TriangleZip','ProfileMask',
        'ProfileGraph','ProfileRules','ReducedExcluded','TriangleOutcomes','ProfileOrbit',
        'ProfileProjection','ProjectionCell','ProjectionGroup','ProjectionRow','ProjectionTarget',
        'ProjectionCoordinates','ProjectionRepresentative','ProjectionRegions','ProjectionPlacement',
        'ProjectionPrefix','ProjectionCovered','ProjectionFinish','JoinCatalogueCore','ProjectionUniversal',
        'ProjectionPeriodic']


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--first',type=int,default=524);p.add_argument('--last',type=int,default=524)
    p.add_argument('--cover',type=Path)
    args=p.parse_args()
    src=Path(__file__).resolve().parent;out=args.output.resolve();out.mkdir(parents=True,exist_ok=True)
    env=os.environ.copy();env['LEAN_PATH']=str(out)
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    if 'version 4.33.1,' not in version:raise SystemExit(version)
    print(version,flush=True)
    def call(arguments):subprocess.run(list(map(str,arguments)),check=True)
    def compile_one(m):
        source=out/(m+'.lean')
        cmd=['lean','-j1','-o',m+'.olean',m+'.lean']
        print(hashlib.sha256(source.read_bytes()).hexdigest(),source.name,flush=True)
        print('+',' '.join(cmd),flush=True)
        run=subprocess.run(cmd,env=env,cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(run.stdout,end='',flush=True)
        (out/(m+'.log')).write_text(run.stdout)
        if run.returncode:raise SystemExit(run.returncode)
        if '#print axioms ' in source.read_text():
            call([sys.executable,src.parent/'checks/audit_lean_log.py',source,out/(m+'.log')])
    for m in CORE:
        shutil.copyfile(src/(m+'.lean'),out/(m+'.lean'))
        compile_one(m)
    call([sys.executable,src/'emit_periodic_columns.py',out/'AllProfileColumns.lean'])
    compile_one('AllProfileColumns')
    if args.cover:
        certificate=args.cover.resolve()
    else:
        call([sys.executable,src/'replay_projected_cover.py',out/'numerical'])
        certificate=out/'numerical/root-projected-sets.tsv.xz'
    call([sys.executable,src/'emit_bulk_projected.py',certificate,out,'--first',args.first,'--last',args.last])
    needed=set()
    for masks in out.glob('ProjectionR*Masks*.lean'):
        for line in masks.read_text().splitlines():
            if line.startswith('public import ProjectionPage'):needed.add(int(line.split('ProjectionPage')[1]))
    call([sys.executable,src/'emit_projection_cells.py',src/'canonical-projection-cells.tsv.xz',out])
    for n in sorted(needed):compile_one(f'ProjectionPage{n}')
    orders=sorted(out.glob('ProjectionR*.order'))
    if not orders:raise SystemExit('no eligible roots in range')
    join_pages,_=layout(src,12)
    join_homes={r:n for n,(rs,_) in enumerate(join_pages) for r in rs}
    seen=set()
    count=0
    for order in orders:
        for m in order.read_text().splitlines():compile_one(m)
        root=int(order.stem[len('ProjectionR'):]);home=join_homes[root]
        if home not in seen:
            call([sys.executable,src/'emit_join_catalogue.py',src/'reduced-sp.tsv.xz',src/'triangle-witnesses.xz',
                  out,'--page',home])
            compile_one(f'JoinPage{home}');seen.add(home)
        call([sys.executable,src/'emit_projection_aggregate.py',out,'--root',root])
        compile_one(f'ProjectionComplete{root}')
        count+=1
    print(f'kernel-checked {count} complete geometric root-cover records',flush=True)
    print('exit status 0',flush=True)


if __name__=='__main__':main()
