"""Interpret the actual fast base, packed antecedents, cross-block rows and one-bit resolution."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json
import sys

def main():
    arg=ArgumentParser(description=__doc__)
    for key in ('source','previous_source','cnf','trace','checker','reproduction','fast_base_tools'):
        arg.add_argument(key,type=Path)
    args=arg.parse_args()
    sys.path[:0]=[str(args.reproduction.resolve()),str(args.fast_base_tools.resolve())]
    import verify_blocks, verify_direct
    from verify_geometric_base import rule_rows
    from geometry_words import fixed
    from base_offsets import decode
    from inputs import original,array
    from encoding import table,ar
    source=args.source.read_text()
    ids,_,clauses,n=original(args.cnf,args.trace)
    coordinates=len(set(l//2 for c in clauses for l in c))
    selected=decode(source,n)
    if selected!=[j-1 for j in ids[:n]]:raise ValueError('wrong geometric input identities')
    spec=[('binomials',119,14),('packedPair',120,8),('pairStarts',120,16),('ruleUnits',7,13),('denseGroups',33,320),('physical',coordinates,16)]
    prior_source=args.previous_source.read_text()
    values={name:fixed(source,name,count,width) for name,count,width in spec}
    if any(v!=array(prior_source,name) for name,v in values.items()):raise ValueError('changed geometric tables')
    frames=[selected[i:i+32] for i in range(0,n,32)]
    equivalent='\n'.join(ar(name,v) for name,v in values.items())+'\n'
    equivalent+='\n'.join(table('baseMask',[sum(1<<(j-page[0]) for j in page) for page in frames],64))+'\n'
    equivalent+=ar('baseOff',[page[0] for page in frames])+'\ndef originalSelector (i : Nat) := baseMaskRead (i / 32)\n'+source
    actual=rule_rows(equivalent,n,args.cnf)
    if actual!=clauses[:n]:raise ValueError('decoded base clauses differ')
    stats=Counter()
    def merge(a,b):
        p=a[0]&b[1]
        q=b[0]&a[1]
        if not p:a,b=b,a;p=q;stats['reverse']+=1
        else:stats['forward']+=1
        if not p or p&(p-1):raise ValueError('non-singleton pivot')
        stats['pivot_bits']+=p.bit_length()
        return ((a[0]^p)|b[0],a[1]|(b[1]^p))
    verify_direct.rule_rows=lambda *_:actual
    verify_blocks.rule_rows=lambda *_:actual
    verify_direct.resolve=merge
    verify_blocks.resolve=merge
    result=verify_blocks.blocks(args.source,args.cnf,args.trace,args.checker)
    if result['recovered_lrat_sha256']!='e5b77036338e6ad6da0b6a22d9209cdf898d232fe8abe8703c1b0e284154cd19':raise ValueError('changed trace')
    # The validator separately executes a flat replay and every block.
    if stats['forward']%2 or stats['reverse']%2 or stats['pivot_bits']%2:raise ValueError('inconsistent two-pass counts')
    result.update(single_positive_pivots=stats['forward']//2,single_reverse_pivots=stats['reverse']//2,
                  total_selected_pivot_bit_lengths=stats['pivot_bits']//2,geometric_lookup_coordinates=coordinates)
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
