"""Compile the mask calculus and independent physical examples on the original adjacent base."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import subprocess
from render import render
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'extrema'))
import importlib.util
spec=importlib.util.spec_from_file_location('pinned_kernel',HERE.parent/'extrema/check.py')
pinned=importlib.util.module_from_spec(spec);spec.loader.exec_module(pinned)
sys.path.insert(0,str(HERE.parent/'erasures'))
from verify import all_rows,verify_tree

def main(out):
    version=subprocess.check_output(['lean','+'+pinned.PIN,'--version'],text=True).strip()
    assert pinned.COMPILER in version and json.loads((out/'plan.json').read_bytes())['worker']=='fc105956bbf4a0a863ba88fad6ab32f2a39f6081'
    shutil.copyfile(HERE/'UnitCover.lean',out/'UnitCover.lean')
    pinned.kernel(out,'UnitCover')
    records=[json.loads(x) for x in (HERE/'examples.jsonl').read_text().splitlines()]
    rows=all_rows()
    for m,t in records:verify_tree(t,m,40-m.bit_count(),rows)
    info=render(records,out)
    for module in ('UnitPilotCells','UnitPilotCases'):pinned.kernel(out,module)
    declarations=[('UnitCover','Erdos142Interval90.UnitCover.'+n) for n in ('fromWindow','leaf','impossible','split','prefix_case')]
    declarations.extend(('UnitPilotCases',n) for n in info['exports'])
    info.update(worker=os.environ['GITHUB_SHA'],compiler=version,exit_status=0,
                axioms=pinned.audit(out,'AuditUnitCover',declarations),
                sources={n:hashlib.sha256((out/n).read_bytes()).hexdigest() for n in ('UnitCover.lean','UnitPilotCells.lean','UnitPilotCases.lean')})
    (out/'unit-kernel-receipt.json').write_text(json.dumps(info,indent=2)+'\n')

if __name__=='__main__':main(Path(sys.argv[1]).resolve())
