"""Cross-check all exact constrained small-prime fixed-point joins."""
import contextlib,io,json
from math import prod
from pathlib import Path
import terminal_smooth_tight as t
from meet_factors import configurations,direct
from smooth_frontier import exponent_bounds

def main():
    checked=[];queries=0
    for q in (7,11,13):
        with contextlib.redirect_stdout(io.StringIO()):cert=t.run(q)
        for row in cert['rows']:
            e=row['e'];support=row['optional_support'];caps=dict(zip(support+[q],exponent_bounds(support+[q])))
            left=[p for p in support if p<=5];right=[p for p in support if p>5]
            def brute(block):
                data=[(1,0,0)]
                for p in block:
                    vals=[] if p in row['forced_prefix_primes'] else [(1,0,0)]
                    vals += [(p**a,int(str(p)+str(a)),len(str(p)+str(a)))for a in range(1,caps[p]+1)]
                    data=[(n*x,c*10**k+z,w+k)for n,c,w in data for x,z,k in vals]
                return data
            one=brute(left);two=brute(right);blk=str(q)+str(e)
            two=[(n*q**e,c*10**len(blk)+int(blk),w+len(blk))for n,c,w in two]
            hits=direct(one,two);assert sorted(hits)==sorted(row['hits'])
            queries+=len(one)*len(two)
        checked.append(q)
    one=json.loads(Path('terminal-smooth-41.json').read_text())
    assert all(not r['hits']for r in one['rows']) and not one['fixed_points']
    receipt=dict(independent_naive_prime_cases=checked,full_cartesian_products=queries,terminal41_exponent_cap=one['unconditional_exponent_cap'],terminal41_residue_counts=sum(x['whole_residues']for x in one['rows']))
    Path('terminal-smooth-tight-replay.json').write_text(json.dumps(receipt,indent=2)+'\n');print(receipt)
if __name__=='__main__':main()
