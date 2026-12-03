"""C3333X3 interface relaxation; no interior tilings are assumed or solved.

Keep all complete V footprints that meet the central cross. Enforce their
nonoverlap, exactly three cross holes, exact corner pattern selectors, and
the four signed balances plus area modulo5 separately for each quadrant.
"""
from collections import defaultdict
from datetime import datetime, timezone
import ast
import hashlib
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import time

sys.dont_write_bytecode = True
import signed_model as m

ROOT = Path(__file__).resolve().parent
OUT = Path('/tmp/w10-180210011b6a-packing/strategy/interface')
SOLVER = '/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical'
# Read only the reviewed generic counter class, without executing any current
# coordinator build/run code. Its mathematical proof applies at cap2 as well.
totalizer_source = (ROOT.parent/'totalizer_model.py').read_text()
counter_node = next(x for x in ast.parse(totalizer_source).body if isinstance(x,ast.ClassDef) and x.name=='Totalizer')
counter_namespace = {}
exec(compile(ast.Module(body=[counter_node],type_ignores=[]),'<reviewed-totalizer-class>','exec'),counter_namespace)
Totalizer = counter_namespace['Totalizer']


def build():
    tiles = [t for t in m.baseline.PYRAMIDS if not m.baseline.cells(t).isdisjoint(m.CROSS)]
    assert len(tiles)==756
    by = defaultdict(list)
    for i,tile in enumerate(tiles,1):
        for p in m.baseline.cells(tile):by[p].append(i)
    number=len(tiles)
    covered={}
    for p in sorted(by):number+=1;covered[p]=number
    cross_holes={}
    for p in sorted(m.CROSS):number+=1;cross_holes[p]=number
    clauses=[]
    for p, ids in sorted(by.items()):
        clauses.extend([-a,-b] for a,b in combinations(ids,2))
        clauses.extend([-i,covered[p]] for i in ids)
        clauses.append([-covered[p]]+ids)
    for p,h in sorted(cross_holes.items()):
        clauses.extend([[covered[p],h],[-covered[p],-h]])
    catalog=m.patterns()
    rows=[(i,p) for i,p in enumerate(catalog) if len(p)==3]
    assert len(rows)==658
    flags=[];values=[]
    for q in range(4):
        selected=[]
        for source_index,pattern in rows:
            number+=1;flag=number
            holes={m.local(q,p) for p in pattern}
            selected.append(dict(flag=flag,catalog_index=source_index,holes=sorted(holes),score=m.score(holes)))
            for p in sorted(holes & set(covered)):
                clauses.append([-flag,-covered[p]])
        fs=[r['flag'] for r in selected]
        clauses.append(fs)
        unary=Totalizer(number,clauses,cap=2)
        bits=unary.count(fs);clauses.append([-bits[1]])
        number=unary.n
        axes=[]
        for axis in range(4):
            groups=defaultdict(list)
            for r in selected:groups[r['score'][axis]].append(r['flag'])
            variables={}
            for value,group in sorted(groups.items()):
                number+=1;variables[value]=number
                clauses.extend([-flag,number] for flag in group)
                clauses.append([-number]+group)
            axes.append(variables)
        flags.append(selected);values.append(axes)
    binary=m.CounterCNF(number,clauses)
    binary.exact_sum([cross_holes[p] for p in sorted(cross_holes)],3)
    area_bits=[]
    for q in range(4):
        qp=sorted(m.QUADS[q]&set(covered))
        assert len(qp)==64 and m.score(m.QUADS[q])==(1,1,1,1)
        bits=binary.sum_bits([covered[p] for p in qp]);area_bits.append(bits)
        for value in range(1<<len(bits)):
            if value%5==1:continue
            if any(v is None and (value>>i)&1 for i,v in enumerate(bits)):continue
            clauses.append([(-v if (value>>i)&1 else v) for i,v in enumerate(bits) if v is not None])
        for axis in range(4):
            positive=[];negative=[]
            for p in qp:
                score=m.cell_score(*p)[axis]
                if score==1:positive.append(covered[p])
                elif score==-1:negative.append(-covered[p])
            for value,var in values[q][axis].items():
                if value>0:positive.extend([var]*value)
                elif value<0:negative.extend([-var]*(-value))
            binary.exact_sum(positive+negative,1+len(negative))
    return dict(tiles=tiles,covered=covered,cross_holes=cross_holes,flags=flags,
                values=values,area_bits=area_bits,variables=binary.n,clauses=clauses)


def verify(model,output):
    true={int(x) for line in output.splitlines() if line.startswith('v ') for x in line[2:].split() if int(x)>0}
    assert all(any((lit>0)==(abs(lit) in true) for lit in clause) for clause in model['clauses'])
    chosen=[t for i,t in enumerate(model['tiles'],1) if i in true]
    used=set()
    for t in chosen:
        pts=m.baseline.cells(t)
        assert len(pts)==5 and pts<=m.BOARD and used.isdisjoint(pts) and not pts.isdisjoint(m.CROSS)
        used|=pts
    cross_holes=m.CROSS-used
    assert len(cross_holes)==3
    for p,v in model['covered'].items():assert (v in true)==(p in used)
    for p,v in model['cross_holes'].items():assert (v in true)==(p in cross_holes)
    quadrants=[];proposed_holes=set(cross_holes)
    for q in range(4):
        selected=[r for r in model['flags'][q] if r['flag'] in true]
        assert len(selected)==1
        row=selected[0];holes=set(map(tuple,row['holes']));covered=used&m.QUADS[q]
        assert len(holes)==3 and holes<=m.QUADS[q] and holes.isdisjoint(used)
        assert len(covered)%5==1
        assert m.add(m.score(covered),m.score(holes))==(1,1,1,1)
        residual=m.QUADS[q]-holes-used
        assert len(residual)%5==0
        quadrants.append(dict(quadrant=q,catalog_index=row['catalog_index'],holes=sorted(holes),
                              interface_covered=len(covered),interface_score=m.score(covered),
                              hole_score=m.score(holes),unfilled_interior_cells=len(residual)))
        proposed_holes|=holes
    assert len(proposed_holes)==15 and m.score(proposed_holes)==(1,1,1,1)
    return dict(verified=True,interface_tile_count=len(chosen),tiles=chosen,
                cross_holes=sorted(cross_holes),quadrants=quadrants,
                proposed_full_board_holes=sorted(proposed_holes),
                uncovered_cells_not_designated_holes=len(m.BOARD-used-proposed_holes),
                scope='Only interface placements are provided. The unfilled quadrant interiors still require actual tilings. This is not a242-tile packing.')


def main():
    before=time.monotonic();model=build();OUT.mkdir(parents=True,exist_ok=True)
    path=OUT/'c3333x3-interface.cnf'
    with path.open('w') as f:
        f.write(f"p cnf {model['variables']} {len(model['clauses'])}\n")
        for clause in model['clauses']:f.write(' '.join(map(str,clause))+' 0\n')
    metadata=dict(case='C3333X3 interface relaxation',variables=model['variables'],clauses=len(model['clauses']),
                  interface_placements=len(model['tiles']),footprint_cells=len(model['covered']),
                  cross_cells=len(model['cross_holes']),interface_cells_per_quadrant=64,
                  input=str(path),input_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  totalizer_class_sha256=hashlib.sha256(ast.get_source_segment(totalizer_source,counter_node).encode()).hexdigest(),
                  catalog_sha256=hashlib.sha256((m.SOURCE/'local-controls.json').read_bytes()).hexdigest(),
                  preparation_seconds=time.monotonic()-before,
                  constraints=['all interface tile footprints pairwise disjoint','exactly3cross holes',
                    'exactly one3-hole catalog pattern per quadrant','catalog holes cannot overlap selected tiles',
                    'each quadrant interface coverage equals1mod5','four exact signed flux components per quadrant'],
                  omitted=['tiling of remaining quadrant interior cells'],
                  scope='Necessary relaxation of C3333X3. No whole-board packing or impossibility is inferred from SAT.')
    (ROOT/'interface-model.json').write_text(json.dumps(metadata,indent=2)+'\n')
    command=[SOLVER,'-t','180','--seed=0','--stats',str(path)]
    started=datetime.now(timezone.utc).isoformat();begin=time.monotonic()
    log=OUT/'c3333x3-interface.log'
    print(json.dumps(dict(started_utc=started,command=command,**metadata)),flush=True)
    with log.open('w') as f:
        try:
            process=subprocess.run(command,stdout=f,stderr=subprocess.STDOUT,timeout=190)
            ret=process.returncode
        except subprocess.TimeoutExpired:ret=None
    output=log.read_text()
    result=dict(started_utc=started,elapsed_seconds=time.monotonic()-begin,command=command,
                returncode=ret,status={0:'UNKNOWN',10:'SAT',20:'UNSAT'}.get(ret,'TIMEOUT' if ret is None else 'ERROR'),
                input_sha256=metadata['input_sha256'],log=str(log),log_sha256=hashlib.sha256(log.read_bytes()).hexdigest(),
                proof_written=False,scope=metadata['scope'])
    if ret==10:result['witness']=verify(model,output)
    (ROOT/'interface-result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='witness'},indent=2),flush=True)
    if 'witness' in result:print(json.dumps({k:v for k,v in result['witness'].items() if k!='tiles'},indent=2),flush=True)


if __name__=='__main__':main()
