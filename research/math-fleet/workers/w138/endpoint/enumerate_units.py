"""Enumerate distinct endpoint unit-mask projections of 15-point W138 models."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile
import time


def census(omitted, old_rows, variable_count, solver, limit, disjoint, destination):
    vertices = tuple(range(1,16))
    pairs = list(combinations(vertices,2))
    triples = list(combinations(vertices,3))
    ids = {t:i for i,t in enumerate(triples,1)}
    rows = list(old_rows)
    indicators = {}
    for color,length in ((False,5),(True,4)):
        for pair in pairs:
            variable_count += 1
            indicator = variable_count
            indicators[color,pair] = indicator
            witnesses = []
            for tail in combinations(range(pair[1]+1,16),length-2):
                arm = pair+tail
                signed = [ids[arm[i:i+3]]*(1 if color else -1) for i in range(length-2)]
                variable_count += 1
                witnesses.append(variable_count)
                rows.extend([(-variable_count,lit) for lit in signed])
                rows.append((variable_count,*[-lit for lit in signed]))
                rows.append((-variable_count,indicator))
            rows.append((-indicator,*witnesses))
    rows.append(tuple(indicators[False,p] for p in pairs))
    if disjoint:
        rows.extend([(-indicators[False,p],-indicators[True,p]) for p in pairs])
    static = ''.join(' '.join(map(str,r))+' 0\n' for r in rows)
    masks = set()
    blocks = []
    started = time.monotonic()
    exhausted = False
    with destination.open('w') as out:
        for index in range(limit):
            dimacs = f'p cnf {variable_count} {len(rows)+len(blocks)}\n'+static+''.join(blocks)
            result = subprocess.run([solver,'-q'],input=dimacs,text=True,capture_output=True,timeout=90)
            if result.returncode==20:
                exhausted = True
                break
            assert result.returncode==10
            vals = {abs(v):v>0 for line in result.stdout.splitlines() if line.startswith('v ')
                    for v in map(int,line[1:].split()) if v}
            mask = tuple(vals[v] for v in indicators.values())
            assert mask not in masks
            masks.add(mask)
            blocks.append(' '.join(str(-v if vals[v] else v) for v in indicators.values())+' 0\n')
            def packed(bits):
                return format(int(''.join('1' if b else '0' for b in bits),2),'x')
            entry = {'omitted':omitted,'orientation':packed(vals[ids[t]] for t in triples),
                     'forced_true':packed(vals[indicators[False,p]] for p in pairs),
                     'forced_false':packed(vals[indicators[True,p]] for p in pairs)}
            out.write(json.dumps(entry,separators=(',',':'))+'\n')
            out.flush()
    return {'omitted':omitted,'disjoint_units':disjoint,'count':len(masks),'exhausted':exhausted,
            'seconds':round(time.monotonic()-started,4),'base_variables':variable_count,
            'base_clauses':len(rows)}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--omitted',type=int,choices=(0,15),required=True)
    parser.add_argument('--solver',required=True)
    parser.add_argument('--limit',type=int,default=128)
    parser.add_argument('--disjoint',action='store_true')
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'source.cnf'
        subprocess.run(['node',str(Path(__file__).with_name('formula.mjs')),str(args.omitted),'0','no-old-five',str(cnf)],check=True)
        data=cnf.read_text().splitlines()
        nv=int(data[0].split()[2])
        geom=[tuple(map(int,row.split()[:-1])) for row in data[1:]]
        # Formula.mjs appends exactly C(15,5) old-false-five forbiddances in this mode.
        old_rows=geom[:-3003]
    receipt=census(args.omitted,old_rows,nv,args.solver,args.limit,args.disjoint,args.out)
    args.out.with_suffix('.summary.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(receipt,flush=True)
