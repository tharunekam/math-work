"""Verify eastern first differences by canonical cells and packed edge rows."""
from hashlib import sha256
import json
from pathlib import Path


def first_bit(z):
    assert z
    return (z & -z).bit_length()-1


def main():
    # The packed representation indexes depth from the right edge.
    rows=[1]
    for _ in range(8192):
        z=rows[-1]
        rows.append(z ^ ((z<<1) | (z<<2)))
    depths=[first_bit(z^1) for z in rows[1:]]
    by_exponent=[depths[(1<<k)-1] for k in range(14)]
    for d,c in enumerate(depths,1):
        assert c == by_exponent[first_bit(d)]
    assert all(x<y for x,y in zip(by_exponent,by_exponent[1:]))
    # An independent evolution uses actual physical coordinates and local words.
    state={0}
    direct=[]
    for t in range(145):
        direct.append(set(state))
        state={i for i in range(-t-1,t+2)
               if ((i-1 in state) != ((i in state) or (i+1 in state)))}
    comparisons=0
    for d in range(32):
        for p in range(1,97):
            cutoff=by_exponent[first_bit(p)]
            for r in range(cutoff+1):
                hit=d+p in direct[d+p+r]
                assert (hit==(d in direct[d+r])) == (r<cutoff)
                comparisons+=1
    source=Path(__file__).resolve().parent.parent / 'w51-rule30-20261205t0202z' / 'lean' / 'Rule30EasternOddScales.lean'
    print(json.dumps({'source_sha256':sha256(source.read_bytes()).hexdigest(),
         'offsets_checked':len(depths),'dyadic_first_mismatches':by_exponent,
         'direct_lattice_site_pairs':32*96,'direct_bit_comparisons':comparisons,
         'kernel_checked':False},indent=2))


if __name__=='__main__':
    main()
