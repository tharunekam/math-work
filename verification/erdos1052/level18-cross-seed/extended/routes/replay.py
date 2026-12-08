"""Rebuild the successor forms from the original JSON and replay every object with Lean 4.33.1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from render_routes import render


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p/'lemmas'/'Level18RouteCriterion.lean').is_file())
COMPILER = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(receipt):
    records=[]
    with tempfile.TemporaryDirectory() as working:
        stage=Path(working)
        env=dict(os.environ)
        env['LEAN_PATH']=os.pathsep.join(filter(None,[working,env.get('LEAN_PATH')]))
        def check(*args):
            result=subprocess.run(args,cwd=stage,env=env,capture_output=True,text=True)
            records.append(dict(command=args,exit_code=result.returncode,stdout=result.stdout,stderr=result.stderr))
            if result.returncode:
                raise RuntimeError(f'{args} returned {result.returncode}\n{result.stdout}{result.stderr}')
            return result.stdout
        version=check('lean','--version')
        if COMPILER not in version:
            raise ValueError(version)
        render(HERE.parent/'certificates.json',stage)
        if digest(stage/'Extended53Routes.lean') != digest(ROOT/'lemmas'/'Extended53Routes.lean'):
            raise ValueError('Generated route assembly differs from the shared source')
        shutil.copyfile(ROOT/'lemmas'/'Level18RouteCriterion.lean',stage/'Level18RouteCriterion.lean')
        sources=[stage/'Level18RouteCriterion.lean',*sorted(stage.glob('Level18RouteBlock*.lean')),
                 *sorted(stage.glob('Level18RouteSection*.lean')),stage/'Extended53Routes.lean']
        for src in sources:
            module=src.stem
            check('lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',module+'.olean',src.name)
            check('leanchecker','--verbose',module)
        shutil.copyfile(HERE/'Audit.lean',stage/'Audit.lean')
        report=check('lean','-j1','-DElab.async=false','-DwarningAsError=true','Audit.lean')
        expected={"'Level18RouteCriterion.forbids_seed' depends on axioms: [propext]",
                  "'Extended53Routes.certified' depends on axioms: [propext]",
                  "'Extended53Routes.excludes' depends on axioms: [propext, Quot.sound]"}
        if set(report.splitlines()) != expected:
            raise ValueError(report)
        receipt.write_text(json.dumps(dict(version=version.strip(),sources={s.name:digest(s) for s in sources},
                                          commands=records),indent=2)+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipt',type=Path)
    replay(parser.parse_args().receipt)
