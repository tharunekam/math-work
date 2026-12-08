"""Verify the archived LRAT files against the physical problem and the saved cardinality gates."""
from pathlib import Path
from hashlib import sha256
import json
import lzma
import sys
from bounds import make_cnf, check_rup

def progression_free(word):
    return all((word & (word >> d) & (word >> (2*d)) & (word >> (3*d))) == 0 for d in range(1,30))

def verify(directory):
    expected=json.loads((directory/'manifest.json').read_bytes())
    rows=expected['cases']
    suffixes={n for n in range(1<<23) if n.bit_count()==14 and progression_free(n)}
    if len(rows)!=len(suffixes) or suffixes!={r['suffix'] for r in rows}:
        raise ValueError('Suffix list is incomplete')
    learned=hints=0
    for r in rows:
        suffix,maximum,witness=(r[k] for k in ('suffix','maximum','witness'))
        assert 0<=witness<1<<45 and witness.bit_count()==maximum
        assert progression_free((suffix<<22)|(witness<<45))
        n,c=make_cnf(suffix,maximum+1)
        dimacs=(f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,clause))+' 0\n' for clause in c)).encode()
        assert n==r['variables'] and len(c)==r['original_clauses'] and sha256(dimacs).hexdigest()==r['cnf_sha256']
        # Every all-negative clause uses only physical variables (1..45). Reconstruct independently.
        actual={frozenset(-lit+44 for lit in clause) for clause in c if all(-45<=lit<0 for lit in clause)}
        left={22+i for i in range(23) if (suffix>>i)&1}
        needed=set()
        for a in range(90):
            for end in range(a+3,90,3):
                d=(end-a)//3
                ap={a,a+d,a+2*d,end}
                if all(i in left or i>=45 for i in ap):
                    needed.add(frozenset(i for i in ap if i>=45))
        assert actual==needed
        proof=lzma.decompress((directory/f'{suffix}.lrat.xz').read_bytes())
        assert len(proof)==r['proof_bytes'] and sha256(proof).hexdigest()==r['proof_sha256']
        l,h=check_rup(c,proof)
        assert (l,h)==(r['learned'],r['propagations'])
        learned+=l; hints+=h
        print(f'{suffix}: exact maximum {maximum}',flush=True)
    print(f'{len(rows)} exact maxima, {learned} derived clauses, {hints} unit-propagation references')
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent)
