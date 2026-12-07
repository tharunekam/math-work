"""Verify the one-parameter upper bound for all 839 near-maximal ordinary families."""
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json
import re

from bernstein import polynomial
from replay import load_packed

HERE=Path(__file__).resolve().parent

def check_band(program,words,site,ordinary):
    leaves=set()
    nodes=0
    for a in range(0,len(words),16):
        selected=words[a:a+16]
        coeff=site/'polynomials.txt'
        result=run([program,'18',coeff],input='\n'.join(selected)+'\n',capture_output=True,text=True,check=True)
        data=[list(map(int,line.split())) for line in result.stdout.splitlines()]
        assert len(data)==len(selected)
        assert all(row[0]==j and row[1]==ordinary for j,row in enumerate(data))
        total=sum(row[2] for row in data)
        m=re.fullmatch(r'families (\d+) vertex_intervals (\d+) nodes (\d+) max_per_family (\d+)\s*',result.stderr)
        assert m and tuple(map(int,m.groups()))==(len(data),len(data)*324,total,max(row[2] for row in data))
        nodes+=total
        leaves.update(tuple(map(int,row.split())) for row in coeff.read_text().splitlines())
    depth=max(polynomial(row) for row in leaves)
    table=''.join(' '.join(map(str,row))+'\n' for row in sorted(leaves))
    return dict(models=len(words),vertex_intervals=len(words)*324,nodes=nodes,terminal_cubics=len(leaves),
                maximum_Bernstein_depth=depth,cubic_table_sha256=sha256(table.encode()).hexdigest())

def main():
    band485=load_packed(HERE/'catalog485.gz',18,485,823)
    band486=(HERE/'types.words').read_text().splitlines()
    assert len(band486)==16
    with TemporaryDirectory() as temp:
        site=Path(temp);program=site/'weights'
        run(['c++','-O3','-std=c++20','-Wall','-Wextra','-Werror',HERE/'one_weight.cpp','-o',program],check=True)
        stats={str(e):check_band(program,words,site,e) for e,words in [(486,band486),(485,band485)]}
        print(json.dumps(stats,indent=2))
        if (HERE/'weight-receipt.json').exists():
            assert stats==json.loads((HERE/'weight-receipt.json').read_text())
if __name__=='__main__':main()
