"""Locate the shared W122 programs in a published checkout or the initial scratch layout."""
from pathlib import Path
import os,shutil,sys,subprocess
here=Path(__file__).resolve().parent
local=here.parents[2]/'verification/mo-511399'
sibling=here.parent/'sadowski-branch-origins'
if not sibling.is_dir():sibling=here.parent/'branch-origins'
sys.path.insert(0,str(sibling))
from prepare import sources as shared_sources
source_dir=shared_sources()
def gp():
    return os.environ.get('PARI_GP') or shutil.which('gp') or str(local/'pari-local/gp-2.17')
def shape_sieve():
    if (local/'shape-sieve').is_file():return local/'shape-sieve'
    exe=here/'build-shape-sieve'
    if not exe.is_file():
        sub=next(p for p in here.parent.rglob('shape_sieve.cpp'))
        subprocess.run(['g++','-std=c++20','-O3',str(sub),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
    return exe
