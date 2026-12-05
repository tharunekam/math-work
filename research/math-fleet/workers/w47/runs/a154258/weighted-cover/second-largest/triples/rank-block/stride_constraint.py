"""Uniform constraint on the extra prime rank from safe triple strides at B=500."""
import argparse
import json
from math import gcd
from pathlib import Path
import sys
import tempfile
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from run import run
from conditional import result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    target=55440
    bound=500
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        run(sys.executable,here.parent/'plan.py',bound,work/'plan')
        spec=json.loads((work/'plan'/'plan.json').read_text())
        L=spec['period_lcm']
        strides={}
        for key in spec['steps']:
            ell=int(key)
            D=L
            u=L
            v=target
            while u%ell==0 and v%ell==0:
                u//=ell;v//=ell
            while u%ell==0:
                u//=ell;D//=ell
            if D!=L:
                assert D%6==0
                strides[key]=D
        assert gcd(*strides.values())==target
        spec['steps']=strides
        spec['step_gcd']=target
        (work/'spec.json').write_text(json.dumps(spec))
        run('cc','-std=c11','-O3','-shared','-fPIC',here.parent/'triple_peak.c','-o',work/'peak.so')
        run(sys.executable,here.parent/'peel.py',work/'spec.json',work/'peel','--library',work/'peak.so',capture=True)
        run(sys.executable,here.parent/'build.py',here.parent.parent.parent/'weighted-core.cpp',work/'solver.cpp')
        run('c++','-std=c++17','-O3',work/'solver.cpp','-o',work/'solver')
        known={}
        record=[]
        for ell,D in strides.items():
            cols=work/'peel'/f'{ell}.txt'
            outcomes=[]
            for parity in (0,1):
                key=cols.read_bytes(),parity
                if key not in known:
                    known[key]=result(run(work/'solver',16384,parity,47,cols,100000000,24,30000,capture=True))
                outcomes.append(known[key])
            record.append({'ell':int(ell),'stride':D,'reduction':json.loads((work/'peel'/f'{ell}.json').read_text()),
                           'parities':outcomes})
        args.output.write_text(json.dumps({'bound':bound,'gcd':target,'lcm':L,'distinct_core_searches':len(known),
            'stride_count':len(record),'blocks':record},indent=2)+'\n')


if __name__=='__main__':
    main()
