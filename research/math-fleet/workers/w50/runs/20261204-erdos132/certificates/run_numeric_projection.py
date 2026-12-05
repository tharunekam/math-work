"""Check rooted profile arithmetic before the independent geometric and terminal banks finish."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

from emit_projection_data_pages import emit
from plan_projected_shards import plan


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=['prepare', 'check', 'bind'])
    p.add_argument('output', type=Path)
    p.add_argument('--support', type=Path)
    p.add_argument('--packet', type=Path, help='sealed arithmetic modules for the requested range')
    p.add_argument('--cover', type=Path)
    p.add_argument('--first', type=int, default=524)
    p.add_argument('--last', type=int, default=524)
    p.add_argument('--range-index', type=int)
    p.add_argument('--shards', type=int, default=96)
    a = p.parse_args()
    src = Path(__file__).resolve().parent
    out = a.output.resolve(); out.mkdir(parents=True, exist_ok=True)
    search = [out] + [p.resolve() for p in [a.packet, a.support] if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,search)))
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    if 'version 4.33.1,' not in version:
        raise SystemExit(version)
    print(version, flush=True)

    def script(name, *args):
        subprocess.run([sys.executable, str(src/name), *map(str,args)], check=True)

    def compile_one(name):
        source = out/(name+'.lean')
        cmd = ['lean','-j1','-o',name+'.olean',name+'.lean']
        print(hashlib.sha256(source.read_bytes()).hexdigest(),name+'.lean',flush=True)
        print('+',' '.join(cmd),flush=True)
        run = subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(run.stdout,end='',flush=True)
        log=out/(name+'.log');log.write_text(run.stdout)
        run.check_returncode()
        if '#print axioms ' in source.read_text():
            subprocess.run([sys.executable,str(src.parent/'checks/audit_lean_log.py'),str(source),str(log)],check=True)

    if a.mode=='prepare':
        script('run_projected_root.py',out,'--support-only')
        pages=emit(src/'canonical-projection-cells.tsv.xz',out)
        for n in sorted(pages):compile_one('ProjectionDataPage'+str(n))
        script('replay_projected_cover.py',out/'numerical')
        shutil.copyfile(out/'numerical/root-projected-sets.tsv.xz',out/'root-projected-sets.tsv.xz')
        print('checked all canonical cell values and the common support; exit status 0',flush=True)
        return
    if a.support is None or a.cover is None or (a.mode=='bind' and a.packet is None):
        p.error('check and bind need --support and --cover; bind also needs --packet')
    if a.range_index is not None:
        item=plan(src,a.shards)[a.range_index]
        a.first,a.last=item['first'],item['last']
        print('coverage range:',item,flush=True)
    raw=out/'source';raw.mkdir(exist_ok=True)
    script('emit_bulk_projected.py',a.cover.resolve(),raw,'--first',a.first,'--last',a.last)
    orders=sorted(raw.glob('ProjectionR*.order'))
    if not orders:raise SystemExit('empty requested range')
    for order in orders:
        r=int(order.stem[len('ProjectionR'):]);root=raw/f'ProjectionComplete{r}.lean'
        if a.mode=='bind':
            script('emit_projection_aggregate.py',raw,'--root',r)
        stage=out if a.mode=='check' else out/'binding'
        script('conditional_root.py',r,raw,stage,'--shared-pages')
        if a.mode=='check':
            for m in (stage/order.name).read_text().splitlines():compile_one(m)
        else:
            discharge=f'ProjectionLightDischarge{r}'
            shutil.copyfile(stage/(discharge+'.lean'),out/(discharge+'.lean'))
            compile_one(discharge)
            candidate=(stage/f'ProjectionAudited{r}.lean').read_text()
            candidate=candidate.replace(f'Erdos132.Coverage.ProjectionAudited{r}',
                                        f'Erdos132.Coverage.ProjectionComplete.R{r}')
            (out/root.name).write_text(candidate);compile_one(root.stem)
    print(f'{len(orders)} rooted numerical certificates {a.mode}; exit status 0',flush=True)


if __name__=='__main__':
    main()
