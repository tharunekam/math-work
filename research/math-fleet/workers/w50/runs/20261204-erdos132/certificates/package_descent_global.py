"""Preserve the source-only closure shared by all smaller-root range archives."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
from emit_projection_data_pages import emit
from run_reduced_projection import CORE


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('aggregate',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--support',required=True,type=Path);a=p.parse_args()
    src=Path(__file__).resolve().parent
    original=src/'archives/root524-lean-source.tar.xz'
    if hashlib.sha256(original.read_bytes()).hexdigest()!='98185c8d5b4af7a0b4f21122c9328df9775aae13dc4f828eeba9b02c7fbc4327':
        raise ValueError('unrecognized original source archive')
    tmp=a.output.resolve();tmp.mkdir(parents=True,exist_ok=True)
    with tarfile.open(original) as tar:
        tar.extractall(tmp,filter='data')
    lean=tmp/'lean'
    for n in CORE:shutil.copyfile(src/(n+'.lean'),lean/(n+'.lean'))
    emit(src/'canonical-projection-cells.tsv.xz',lean)
    subprocess.run([sys.executable,str(src/'emit_projection_cells.py'),str(src/'canonical-projection-cells.tsv.xz'),str(lean)],check=True)
    for n in (a.aggregate/'descent-index.order').read_text().splitlines():
        shutil.copyfile(a.aggregate/(n+'.lean'),lean/(n+'.lean'))
    generator=tmp/'inputs';generator.mkdir(exist_ok=True)
    for name in ('emit_reduced_projection.py','emit_six_reroots.py','run_reduced_projection.py',
                 'split_reduced_masks.py','emit_bulk_projected.py','emit_projection_cells.py','emit_projection_data_pages.py',
                 'emit_projection_adapters.py','projected_domains.py','conditional_root.py','compact_projection_rows.py',
                 'emit_joined_parent.py','emit_descent_index.py','reroot_six_profiles.cpp','make_witnesses.cpp',
                 'verify_six_reroots.py','run_six_reroots.py','models.tsv','canonical-projection-adapters.tsv.xz',
                 'canonical-projection-cells.tsv.xz','reduced-sp.tsv.xz','triangle-witnesses.xz',
                 'reduced-obstructions-256.json','relaxed-nine-selected.json'):
        shutil.copyfile(src/name,generator/name)
    for name in ('root-projected-sets.tsv.xz','rerooted.tsv.xz','reduced-ranges.json'):
        shutil.copyfile(a.support/name,generator/name)
    (tmp/'README.md').write_text(
        '# Nine-site classification from smaller six-site roots\n\n'
        'Extract this archive to `proof/global/` and each of the 64 range source archives to a distinct '
        '`proof/range-N/` directory. Use Lean 4.33.1 at commit '
        '`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.\n\n'
        '```sh\npython proof/global/recheck_projection_source_tree.py proof clean-objects --targets DescentExhaustive\n```\n\n'
        'Each range manifest records the SHA-256 of every generated Lean source. '
        'The green job receipt and source archive for the earlier direct root 524 canary are included for provenance.\n')
    files=sorted(f for f in tmp.rglob('*') if f.is_file() and f.name!='sha256sums.txt')
    (tmp/'sha256sums.txt').write_text(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+str(f.relative_to(tmp))+'\n' for f in files))
    print('global source and inputs:',len(files),'files')


if __name__=='__main__':main()
