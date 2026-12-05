"""Rebuild the original H1 geometric input proof in an isolated directory."""
from pathlib import Path
import os,sys
Q=Path(__file__).resolve().parent;N=Q.parent/'native';W=Q/'whole';G=Q.parent/'opt-upstream'
sys.path.insert(0,str(N));import check_geom_inputs as verify
for name in ['H1-f16-source-table.lean','GeometrySound.olean','PhysicalAtoms.olean','FiniteRules.olean']:
    f=W/name
    if not f.exists():f.symlink_to(N/name)
if not (Q/'opt-upstream').exists():(Q/'opt-upstream').symlink_to(G,target_is_directory=True)
verify.HERE=W
verify.run('H1-f16',os.environ.get('LEAN',str(Q.parents[2]/'checker-runtime/lean/bin/lean')))
