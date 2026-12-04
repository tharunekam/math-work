"""Replay the three exact high-integer sweeps and compare their minima."""
import json
from pathlib import Path
from subprocess import run
import tempfile

here = Path(__file__).resolve().parent
cfg = json.loads((here/'classes.json').read_text())
with tempfile.TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/'sweep')
    run(['c++','-O3','-std=c++17',str(here/'sweep.cpp'),'-o',exe], check=True)
    for name, lo, hi in [('short',10**13,10**14), ('middle',10**14+1,10**15),
                         ('high',10**15+1,10**16)]:
        result = run([exe,str(lo),str(hi),str(cfg['modulus']),
                      *[str(c['r']) for c in cfg['classes']]],capture_output=True,check=True)
        assert result.stdout == (here/(name+'.log')).read_bytes()
print('All three sweep logs reproduced exactly.')
