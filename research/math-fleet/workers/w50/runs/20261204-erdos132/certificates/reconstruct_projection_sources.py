"""Write version-pinned generators, inputs, and exact generated Lean sources for the classification."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import re
import shutil
import subprocess
import sys

archived=Path(__file__).resolve().parent/'inputs/binding/certificates'
if archived.is_dir():sys.path.insert(0,str(archived))

from run_projected_root import CORE
from plan_projected_shards import plan

PYTHON = ['run_numeric_projection.py','run_projected_root.py','run_projection_cells.py','run_join_replay.py',
          'run_projection_adapters.py','check_projection_import.py','plan_projected_shards.py',
          'conditional_root.py','projected_domains.py','emit_bulk_projected.py','emit_projection_aggregate.py',
          'emit_projection_data_pages.py','emit_projection_cells.py','emit_projection_adapters.py',
          'emit_join_catalogue.py','emit_joined_parent.py','emit_periodic_columns.py','replay_projected_cover.py']
DATA = ['canonical-projection-cells.tsv.xz','canonical-projection-adapters.tsv.xz','relaxed-nine-selected.json',
        'selected-projection-masks.tsv.xz','models.tsv','reduced-sp.tsv.xz','triangle-witnesses.xz']


def digest(f):
    with f.open('rb') as stream:return hashlib.file_digest(stream,'sha256').hexdigest()


def copy(src,dest):
    dest.parent.mkdir(parents=True,exist_ok=True)
    if dest.exists() and digest(dest)!=digest(src):
        raise ValueError('conflicting generated source '+str(dest))
    if not dest.exists():shutil.copyfile(src,dest)


def runner(tree,name,*args):
    subprocess.run([sys.executable,str(tree/(name+'.py')),*map(str,args)],check=True)


def freeze_inputs(root,dest):
    names={name for name in PYTHON+DATA+[m+'.lean' for m in CORE+['JoinRootSupport']] if (root/name).is_file()}
    cpp=['projected_cover.cpp'] if (root/'projected_cover.cpp').is_file() else []
    while cpp:
        n=cpp.pop()
        if n in names:continue
        names.add(n)
        cpp.extend(re.findall(r'^#include\s+"([^"]+)"',(root/n).read_text(),re.M))
    for n in sorted(names):copy(root/n,dest/'certificates'/n)
    copy(root.parent/'checks/audit_lean_log.py',dest/'checks/audit_lean_log.py')


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=['global','range'])
    p.add_argument('out',type=Path);p.add_argument('--numeric',type=Path,required=True)
    p.add_argument('--release',type=Path);p.add_argument('--geometry',type=Path);p.add_argument('--joins',type=Path)
    p.add_argument('--bind',type=Path);p.add_argument('--compiled',type=Path);p.add_argument('--cover',type=Path)
    p.add_argument('--range-index',type=int);p.add_argument('--shards',type=int,default=96)
    p.add_argument('--first',type=int);p.add_argument('--last',type=int)
    p.add_argument('--direct',action='store_true',help='archive the original direct numeric implementation')
    a=p.parse_args();out=a.out.resolve();out.mkdir(parents=True,exist_ok=False);num=a.numeric.resolve()
    bind=a.bind.resolve() if a.bind else Path(__file__).resolve().parent
    generated=out/'lean';generated.mkdir(exist_ok=True)
    if a.mode=='global':
        if not a.geometry or not a.joins or not a.release:p.error('global mode requires exact repository inputs for all three jobs')
        trees={'numeric':num,'geometry':a.geometry.resolve(),'joins':a.joins.resolve(),'binding':bind}
        for label,tree in trees.items():freeze_inputs(tree,out/'inputs'/label)
        copy(a.release,out/'release.json')
        if not a.cover:p.error('global mode requires the exact compressed subset certificate')
        with lzma.open(a.cover,'rb') as stream:
            uncompressed=hashlib.file_digest(stream,'sha256').hexdigest()
        if uncompressed!='0cef460267183c3c2842ddc3092b53fd6eae46a04ce2afbf2c866dd8fd2928ec':
            raise ValueError('unexpected raw old-site subset certificate')
        copy(a.cover,out/'inputs/selected-row-subsets.tsv.xz')
        copy(Path(__file__),out/'reconstruct_projection_sources.py')
        copy(bind/'recheck_projection_source_tree.py',out/'recheck_projection_source_tree.py')
        copy(bind.parent/'checks/audit_lean_log.py',out/'audit_lean_log.py')
        for m in CORE+['JoinRootSupport']:copy(bind/(m+'.lean'),generated/(m+'.lean'))
        runner(num,'emit_periodic_columns',out/'full-column-source.txt','--split-dir',generated)
        if not a.direct:runner(num,'emit_projection_data_pages',num/'canonical-projection-cells.tsv.xz',generated)
        runner(trees['geometry'],'emit_projection_cells',trees['geometry']/'canonical-projection-cells.tsv.xz',generated)
        runner(trees['joins'],'emit_join_catalogue',trees['joins']/'reduced-sp.tsv.xz',trees['joins']/'triangle-witnesses.xz',generated)
        runner(bind,'emit_projection_aggregate',generated)
        (out/'SOURCE_REPLAY.md').write_text(
            '# Source-only replay\n\n'
            'Use Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. '
            'Extract the global archive and all 96 range archives into one replay directory. '
            'Each archive contains its own source hashes. From the replay directory run the following.\n\n'
            '```sh\nfor d in global range-*; do (cd "$d" && sha256sum -c sha256sums.txt) || exit 1; done\n'
            'python global/recheck_projection_source_tree.py . fresh-objects --targets ProjectionExhaustive\n```\n\n'
            'To replay a single root, extract the global archive and the range that contains it, '
            'then replace the target with ProjectionComplete followed by its catalogue ID. '
            'The checker builds every transitive custom import in a fresh directory from Lean source. '
            'The inputs directory preserves the exact numerical, normalized geometric, terminal-join, '
            'and binding generators and input tables. The release file identifies the original Git commits and Actions runs.\n')
    else:
        if a.compiled is None or a.cover is None:p.error('range mode requires --compiled and --cover')
        if a.range_index is not None:
            limits=plan(num,a.shards)[a.range_index];first,last=limits['first'],limits['last']
        elif a.first is not None and a.last is not None:first,last=a.first,a.last
        else:p.error('provide --range-index or both --first and --last')
        raw=out/'canonical';runner(num,'emit_bulk_projected',a.cover.resolve(),raw,'--first',first,'--last',last)
        count=0
        for order in sorted(raw.glob('ProjectionR*.order')):
            r=int(order.stem[len('ProjectionR'):])
            if a.direct:
                for m in order.read_text().splitlines():copy(raw/(m+'.lean'),generated/(m+'.lean'))
            else:
                split=out/'replay';runner(num,'conditional_root',r,raw,split,'--shared-pages')
                for m in (split/order.name).read_text().splitlines():copy(split/(m+'.lean'),generated/(m+'.lean'))
                copy(a.compiled/f'ProjectionLightDischarge{r}.lean',generated/f'ProjectionLightDischarge{r}.lean')
            copy(a.compiled/f'ProjectionComplete{r}.lean',generated/f'ProjectionComplete{r}.lean')
            count+=1
        if not count:raise ValueError('no reconstructed roots')
        for d in ['canonical','replay']:
            if (out/d).is_dir():shutil.rmtree(out/d)
        (out/'range.json').write_text(json.dumps({'first':first,'last':last,'roots':count,
                                                    'numeric_mode':'direct' if a.direct else 'separately bound'},indent=2)+'\n')
    files=[f for f in out.rglob('*') if f.is_file() and f.name!='sha256sums.txt']
    (out/'sha256sums.txt').write_text(''.join(digest(f)+'  '+str(f.relative_to(out))+'\n' for f in sorted(files)))
    print('archived',len(files),'source and input files')


if __name__=='__main__':
    main()
