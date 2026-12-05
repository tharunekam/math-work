"""Stream the two-slice witness table into the independent full-field replay.

Independently verify complete CRT coverage, save only surviving rows and hashes.
"""
import argparse
import csv
from contextlib import ExitStack
import hashlib
import json
from collections import Counter
from math import gcd, lcm
from pathlib import Path
import subprocess


def totient(n):
    result, rest = n, n
    p = 2
    while p*p <= rest:
        if rest % p == 0:
            result -= result//p
            while rest % p == 0:
                rest //= p
        p += 1
    return result-result//rest if rest>1 else result


def good(path):
    with Path(path).open() as source:
        return [int(row['d']) for row in csv.DictReader(source)
                if int(row['uniformity_or_lower_bound']) in (2, 4)]


def allowed_residues(m, s, projections):
    q = 1 << m
    modulus, allowed = 1, {0}
    for n, path in projections:
        n = int(n)
        if 2*m % n:
            raise ValueError('projection degree must divide the field degree')
        p = (1 << n)-1
        left, right = gcd(p,q-1), gcd(p,q+1)
        assert left * right == p
        residues = {(d << j) % p for d in good(path) for j in range(n)}
        possible = {d % right for d in residues if d % left == s % left}
        composite = lcm(modulus, right)
        allowed = {v for v in range(composite) if v % modulus in allowed and
                   v % right in possible and gcd(v, composite)==1}
        modulus = composite
    assert {(-v) % modulus for v in allowed} == allowed
    count, rem = divmod(len(allowed)*totient(q+1), 2*totient(modulus))
    assert not rem
    return modulus, allowed, count


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('m', type=int)
    parser.add_argument('low_bits')
    parser.add_argument('torus_generator')
    parser.add_argument('base', type=Path)
    parser.add_argument('sieve')
    parser.add_argument('replay')
    parser.add_argument('out', type=Path)
    parser.add_argument('--projection', nargs=2, action='append', default=[])
    args=parser.parse_args()
    dest=args.out
    dest.mkdir(exist_ok=True,parents=True)
    specs={s:allowed_residues(args.m,s,args.projection) for s in good(args.base)}
    counts=Counter()
    last_residue = {}
    digest=hashlib.sha256()
    low=args.low_bits
    argv=[str(Path(args.sieve).resolve()),str(args.m),low,str(args.base)]
    for n, path in args.projection:argv.extend((n, path))
    with ExitStack() as stack:
        diag=stack.enter_context((dest/'slice.log').open('wb'))
        checked=stack.enter_context((dest/'replay.log').open('wb'))
        generated=stack.enter_context(subprocess.Popen(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,bufsize=1<<20))
        first_line=generated.stderr.readline()
        diag.write(first_line)
        expected_prefix=f"m={args.m} trace of chosen torus generator=".encode()
        if not first_line.startswith(expected_prefix):
            raise ValueError(f"failed to initialize sweep: {first_line!r}")
        trace=str(int(first_line[len(expected_prefix):]))
        if args.torus_generator!='auto' and trace!=args.torus_generator:
            raise ValueError("the reported torus generator disagrees with the requested generator")
        replay=[str(Path(args.replay).resolve()),str(args.m),low,trace,'/dev/stdin']
        verification=stack.enter_context(subprocess.Popen(replay,stdin=subprocess.PIPE,stdout=checked,stderr=checked,bufsize=1<<20))
        survivors=stack.enter_context((dest/'survivors.csv').open('wb'))
        header=generated.stdout.readline()
        assert header.startswith(b'subfield,torus,verdict,')
        digest.update(header)
        verification.stdin.write(header)
        survivors.write(header)
        for row in generated.stdout:
            digest.update(row)
            verification.stdin.write(row)
            a,b,result,rest=row.split(b',',3)
            s,r=int(a),int(b)
            modulus,allowed,_=specs[s]
            assert r%modulus in allowed and 1<=r<=1<<(args.m-1)
            assert gcd(r,(1<<args.m)+1)==1
            assert r > last_residue.get(s, 0), (s, r, "repeated or unordered torus residue")
            last_residue[s] = r
            counts[s]+=1
            if result==b'survives':
                survivors.write(row)
            else:
                assert result==b'6'
        verification.stdin.close()
        diag.write(generated.stderr.read())
        assert generated.wait()==0 and verification.wait()==0
    for s,(_,_,expected) in specs.items():
        assert counts[s]==expected,(s,counts[s],expected)
    report={'m':args.m,'slice_sha256':digest.hexdigest(),'counts_per_base':dict(sorted(counts.items())),
            'normalized_rows':sum(counts.values()),'replay':(dest/'replay.log').read_text().strip(),
            'sieve':(dest/'slice.log').read_text().strip()}
    (dest/'stream-result.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))

if __name__=='__main__':
    main()
