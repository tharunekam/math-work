"""Reconstruct exact learned clauses solely from their unordered certified ancestors.

The pure-literal boundary seeds unit propagation but is never trusted as an implication.
A learned clause is a weakening of explicit binary resolutions of verified ancestors.
"""
from argparse import ArgumentParser
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).parent/'reproduce'))
from inputs import original

TAUT = (1,1)

def encode(row):
    p=n=0
    for x in row:
        if x%2: p |= 1<<(x//2)
        else: n |= 1<<(x//2)
    return p,n

def resolve(a,b):
    p=a[0]&b[1]
    if not p: a,b=b,a;p=a[0]&b[1]
    bit=1<<max(0,p.bit_length()-1)
    return (a[0]^bit)|b[0], a[1]|(b[1]^bit)

def recover(lookup, parents):
    rows=[(i,lookup(i)) for i in parents]
    p=q=0
    for _,(a,b) in rows: p|=a;q|=b
    both=p&q;p^=both;q^=both
    boundary=p,q
    reasons=[];checks=0
    for _ in range(len(rows)+1):
        rest=[]
        for i,(a,b) in rows:
            checks+=1
            ap=a-(a&p);bn=b-(b&q)
            if ap==0 and bn==0:
                out=(a,b);hints=[j for j,_ in reasons]+[i];used=0
                for _,why in reversed(reasons):
                    out=resolve(out,why); used+=1
                return ((out[0]|boundary[0],out[1]|boundary[1]),hints,checks,used,boundary)
            if ap and not bn and ap&(ap-1)==0:
                if not q&ap: q|=ap;reasons.append((i,(a,b)))
            elif bn and not ap and bn&(bn-1)==0:
                if not p&bn:p|=bn;reasons.append((i,(a,b)))
            else: rest.append((i,(a,b)))
        if len(rows)==len(rest):break
        rows=rest
    return (TAUT[0]|boundary[0],TAUT[1]|boundary[1]), [],checks,0,boundary

def tests():
    # Both clauses are true when both variables agree. Their pure union is empty.
    cycle=[(1,2),(2,1)]
    assert recover(cycle.__getitem__,[0,1])[:2]==(TAUT,[])
    # A genuine contradiction with two units and an opposing disjunction.
    trio=[(3,0),(0,1),(0,2)]
    assert recover(trio.__getitem__,[0,1,2])[0]==(0,0)
    # Sound even when missing, duplicate, or nonsensical parent indexes are supplied.
    assert recover(lambda i:TAUT,[18,18,232])[0]!= (0,0)

def run(cnf,certificate,check,sets=None,source=None):
    ids,clauses,lits,base=original(cnf,certificate)
    positions={v:i for i,v in enumerate(ids)}
    known=list(map(encode,lits[:base]));tests()
    if source is not None:
        from verify_geometric_base import rule_rows
        parsed=rule_rows(source.read_text(),base,cnf)
        if parsed!=lits[:base]:raise ValueError('source geometric input mismatch')
        known=list(map(encode,parsed))
    digest=sha256();hints=attempts=steps=0;largest=0
    with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
        output=Path(tmp)/'reconstructed.lrat'
        with gzip.open(certificate,'rt') as trace,output.open('wb') as replay:
            for k,s in enumerate(trace):
                terms=list(map(int,s.split()));z=terms.index(0,1)
                want=sorted(positions[j] for j in terms[z+1:-1])
                if len(want)!=len(set(want)):raise ValueError('duplicate original antecedent')
                parents=want if sets is None else sets[k]
                if sorted(parents)!=want:raise ValueError(f'parent decoder disagreement on row {k}')
                if any(i>=len(known) for i in parents):raise ValueError('future reference')
                derived,chain,work,used,bound=recover(known.__getitem__,parents)
                expected=encode(lits[base+k])
                if derived!=expected or bound!=expected or not chain:
                    raise ValueError(f'row {k}, derived xor expected: {derived[0]^expected[0]}, {derived[1]^expected[1]}')
                known.append(derived)
                raw=' '.join(map(str,[ids[base+k],*clauses[base+k],0,*(ids[j] for j in chain),0]))+'\n'
                blob=raw.encode();replay.write(blob);digest.update(blob)
                hints+=len(chain);attempts+=work;steps+=used;largest=max(largest,len(chain))
        if not known[-1]==(0,0): raise ValueError('last inferred clause is nonempty')
        c=subprocess.run([str(check.resolve()),str(cnf.resolve()),str(output)],text=True,capture_output=True)
        if c.returncode or 'VERIFIED' not in c.stdout:raise ValueError(c.stdout+c.stderr)
    return dict(source_sha256=sha256(source.read_bytes()).hexdigest() if source else None,source_bytes=source.stat().st_size if source else None,input_cnf_sha256=sha256(cnf.read_bytes()).hexdigest(),input_lrat_sha256=sha256(gzip.decompress(certificate.read_bytes())).hexdigest(),originals=base,learned=len(known)-base,exact_resolution_clauses=len(known)-base,final_empty=True,checks=attempts,recovered_hints=hints,binary_resolutions=steps,largest_chain=largest,satisfiable_cycle_rejected=True,recovered_lrat_sha256=digest.hexdigest(),checker_sha256=sha256(check.read_bytes()).hexdigest(),checker_stdout=c.stdout,checker_exit=c.returncode)
if __name__=='__main__':
    p=ArgumentParser();p.add_argument('cnf',type=Path);p.add_argument('certificate',type=Path);p.add_argument('lrat_check',type=Path);p.add_argument('--sets',type=Path,help='one JSON array of dense antecedent IDs per learned row, in the order yielded by the decoder')
    p.add_argument('--source',type=Path);p.add_argument('--decoder',type=Path,help='independent exact parent-set table decoder with function decode(Path)')
    a=p.parse_args();sets=json.loads(a.sets.read_text()) if a.sets else None
    if a.decoder:
        import runpy
        if a.source is None:raise ValueError('the parent decoder requires a source')
        _,actual=runpy.run_path(str(a.decoder))['decode'](a.source)
        if sets is not None and actual[:len(sets)]!=sets:raise ValueError('independent decoder mismatch')
        sets=actual
    print(json.dumps(run(a.cnf,a.certificate,a.lrat_check,sets,a.source),indent=2))
