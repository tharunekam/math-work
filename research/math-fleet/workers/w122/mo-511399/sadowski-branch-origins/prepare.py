"""Make the previously published search components available for this replay."""
from pathlib import Path
import hashlib
import shutil
import subprocess

p=Path(__file__).resolve().parent
spec={
    'general_indexed_ball.cpp':'external-saturation',
    'indexed_origins.hpp':'two-saturation',
    'elliptic.hpp':'rational-halving',
    'new_origins.hpp':'rational-halving',
    'all_origins.py':'reverse-normalization',
    'reverse_points.py':'reverse-normalization',
    'pell_fibers.py':'square-ratio',
}
def sources():
    local=p.parents[2]/'verification/mo-511399'
    if all((local/name).is_file() for name in spec):return local
    d=p/'build';d.mkdir(exist_ok=True)
    for name,fold in spec.items():
        choices=[p.parent/fold/name,local/name]
        target=next((f for f in choices if f.is_file()),None)
        if target is None:raise FileNotFoundError(name)
        if not (d/name).is_file() or target.read_bytes()!=(d/name).read_bytes():
            shutil.copyfile(target,d/name)
    return d

def build():
    d=sources()
    subprocess.run(['g++','-std=c++20','-O3',str(d/'general_indexed_ball.cpp'),'-lgmpxx','-lgmp','-o',str(p/'pair')],check=True)
if __name__=='__main__':build()
