"""Build, verify and seal the smaller-root classification; all generated proof payloads are reproducible."""
import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys

CORE = ('ProfileReindex','ProjectionDescent','ProjectionReroot','ProjectionRerootCatalog',
        'ProjectionReducedFinish','ProjectionMaskCache','JoinRootSupport','ProjectionDescentIndex')


def plan(folder, table, parts):
    excluded=set(json.loads((folder/'relaxed-nine-selected.json').read_text())['chosen_ids'])
    roots=[int(i) for i,tag,n,model in (s.split() for s in (folder/'models.tsv').read_text().splitlines())
           if n=='6' and int(i) not in excluded]
    cost={r:1 for r in roots}
    with table.open() as f:
        for s in f:
            r,x,flag,*rest=s.split();cost[int(r)] += 4 if flag=='K' else 1
    boundaries=[];pos=done=0;tot=sum(cost.values())
    for index in range(parts):
        start=pos;prev=done
        while pos<len(roots)-(parts-index-1):
            if pos>start and done*parts>=tot*(index+1):break
            done+=cost[roots[pos]];pos+=1
        boundaries.append({'index':index,'first':roots[start],'last':roots[pos-1],'roots':pos-start,'weight':done-prev})
    if pos!=len(roots):raise ValueError('incomplete root range allocation')
    return boundaries


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['prepare','check','bind','aggregate'])
    p.add_argument('output',type=Path)
    p.add_argument('--support',type=Path,required=True)
    p.add_argument('--geometry',type=Path)
    p.add_argument('--packet',type=Path)
    p.add_argument('--first',type=int,default=0);p.add_argument('--last',type=int,default=5524)
    p.add_argument('--shards',type=int,default=64);p.add_argument('--range-index',type=int)
    a=p.parse_args();src=Path(__file__).resolve().parent
    out=a.output.resolve();out.mkdir(parents=True,exist_ok=True)
    support=a.support.resolve()
    path=[out]+[x.resolve() for x in (a.packet,a.geometry) if x]+[support]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,path)))
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    if 'version 4.33.1,' not in version or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
        raise RuntimeError(version)
    print(version,flush=True)

    def compile_one(n):
        f=out/(n+'.lean')
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name,flush=True)
        cmd=['lean','-j1','-o',n+'.olean',f.name]
        print('+',' '.join(cmd),flush=True)
        run=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        log=out/(n+'.log')
        log.write_text(run.stdout)
        print(log.read_text(),end='',flush=True)
        run.check_returncode()
        if '#print axioms ' in f.read_text():
            subprocess.run([sys.executable,str(src.parent/'checks/audit_lean_log.py'),str(f),str(log)],check=True)

    if a.mode=='aggregate':
        if a.packet is None:raise ValueError('the aggregate requires the checked root objects')
        subprocess.run([sys.executable,str(src/'emit_descent_index.py'),str(out)],check=True)
        for n in (out/'descent-index.order').read_text().splitlines():
            compile_one(n)
        print('all 4,925 root descent steps imply the unrestricted six-to-nine theorem; exit status 0',flush=True)
        return

    if a.mode=='prepare':
        for n in CORE:
            shutil.copyfile(src/(n+'.lean'),out/(n+'.lean'));compile_one(n)
        raw=out/'regenerated'
        subprocess.run([sys.executable,str(src/'run_six_reroots.py'),str(raw)],check=True)
        with (raw/'rerooted.tsv').open('rb') as i,lzma.open(out/'rerooted.tsv.xz','wb',preset=3) as o:
            shutil.copyfileobj(i,o)
        slices=plan(src,raw/'rerooted.tsv',a.shards)
        (out/'reduced-ranges.json').write_text(json.dumps(slices,indent=2)+'\n')
        print('reduced support, witness table and',len(slices),'ranges; exit status 0',flush=True)
        return
    witness=out/'rerooted.tsv'
    with lzma.open(support/'rerooted.tsv.xz','rb') as i,witness.open('wb') as o:shutil.copyfileobj(i,o)
    if a.range_index is not None:
        item=json.loads((support/'reduced-ranges.json').read_text())[a.range_index]
        a.first,a.last=item['first'],item['last']
        print('range',item,flush=True)
    subprocess.run([sys.executable,str(src/'emit_reduced_projection.py'),str(support/'root-projected-sets.tsv.xz'),
                    str(witness),str(out),'--first',str(a.first),'--last',str(a.last),'--shared-pages'],check=True)
    orders=sorted(out.glob('DescentR*.order'))
    if not orders:raise ValueError('empty rooted range')
    for order in orders:
        r=int(order.stem[len('DescentR'):])
        if a.mode=='bind':
            if a.packet is None or a.geometry is None:raise ValueError('binding needs the verified numeric packet and geometric pages')
            modules=[f'DescentLightDischarge{r}',f'DescentComplete{r}']
        else:modules=order.read_text().splitlines()
        for n in modules:compile_one(n)
    print(f'{len(orders)} rooted smaller-root certificates {a.mode}; exit status 0',flush=True)


if __name__=='__main__':main()
