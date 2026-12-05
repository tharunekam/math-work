"""Replay the B500 obstruction when the extra prime's Fibonacci rank divides the specified integer.

The mathematical hypothesis is z(Q) | g: the rank divides g.
"""
import argparse
from collections import Counter
import json
from math import lcm
from pathlib import Path
import sys
import tempfile

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from plan import period
from run import run
sys.path.insert(0,str(here.parent/'selected-factors'))
from fixed_checks import compressed_column,pairs


def result(line):
    data={k:int(v) for k,v in (item.split('=') for item in line.split())}
    assert data['cover']==0,data
    return data


def summarize(catalog):
    ans=[]
    for parity in (0,1):
        sample=pairs(parity,16384)
        bounds=[]
        for item in catalog['candidates']:
            q=item['prime']
            T, ids=compressed_column(q,sample,catalog['g'])
            assert T==item['period']
            bounds.append([q,max(Counter(ids).values())])
        ans.append({'parity':parity,'max':max(v for _,v in bounds),'prime_peaks':bounds})
    return ans


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('catalog',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    catalog=json.loads(args.catalog.read_text())
    g=catalog['g']
    assert g in (5040,55440) and catalog['maximum_rank']==503
    # ell=13 and ell=11 give convenient ordinary core lift certificates.
    ell='13' if g==5040 else '11'
    peaks=summarize(catalog)
    base_src=here.parent.parent.parent/'weighted-core.cpp'
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        run(sys.executable,here.parent/'plan.py',500,work/'plan')
        spec=json.loads((work/'plan'/'plan.json').read_text())
        spec['steps']={ell:spec['steps'][ell]}
        (work/'only.json').write_text(json.dumps(spec))
        run('cc','-std=c11','-O3','-shared','-fPIC',here.parent/'triple_peak.c','-o',work/'peak.so')
        run(sys.executable,here.parent/'peel.py',work/'only.json',work/'peel','--library',work/'peak.so',capture=True)
        reduction=json.loads((work/'peel'/f'{ell}.json').read_text())
        core=reduction['core']
        lcm_core=lcm(6,*map(period,core))
        assert lcm_core%(2*g)==0
        corefile=work/'core.txt'
        corefile.write_text(''.join(str(p)+'\n' for p in core))
        tests=[]
        for name in ('short','blocks'):
            src=work/f'{name}.cpp'
            run(sys.executable,here/f'build_{name}.py',base_src,src)
            run('c++','-std=c++17','-O3',src,'-o',work/name)
        for parity in (0,1):
            rsmall=result(run(work/'short',16384,parity,47,corefile,100000000,36,peaks[parity]['max'],capture=True))
            rlarge=result(run(work/'blocks',256,parity,47,corefile,100000000,48,504,capture=True))
            tests.append({'short_rank':rsmall,'large_rank':rlarge})
        args.output.write_text(json.dumps({'bound':500,'assumed_prime_exceeds':2200,'rank_divides':g,
            'catalog_size':len(catalog['candidates']),'certificate_stride':spec['steps'][ell],
            'periods_core_lcm':lcm_core,'ordinary_reduction':reduction,'short_rank_capacities':peaks,
            'searches':tests},indent=2)+'\n')


if __name__=='__main__':
    main()
