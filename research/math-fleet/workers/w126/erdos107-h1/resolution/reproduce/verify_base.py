"""Replay packed geometric inputs, projected to the independently audited W93 reference reader."""
import json,re,sys
from collections import Counter
from pathlib import Path
from hashlib import sha256
from base_offsets import d,decode,array
from geometry_words import fixed
from inputs import original
from encoding import table,ar
import verify_direct,verify_w93 as verifier
from verify_geometric_base import rule_rows as geometry_rows

def verify(source_path,cnf,trace,c,registered_path):
    source=source_path.read_text();ids,_,rows,b=original(cnf,trace)
    selected=decode(source,b)
    if selected!=[i-1 for i in ids[:b]]:raise ValueError('base IDs differ from independent trace')
    originals=[('binomials',119,14),('packedPair',120,8),('pairStarts',120,16),('ruleUnits',7,13),('denseGroups',33,320),('physical',len(set(x//2 for row in rows for x in row)),16)]
    packed='def physicalWord' in source
    if packed:
        refs={n:fixed(source,n,cnt,w) for n,cnt,w in originals}
    else:
        refs={n:array(source,n) for n,_,_ in originals}
    old=source
    if packed:old='\n'.join(ar(n,ref) for n,ref in refs.items())+'\n'+old
    groups=[selected[i:i+32] for i in range(0,b,32)]
    old='\n'.join(table('baseMask',[sum(1<<(x-g[0]) for x in g) for g in groups],64))+'\n'+ar('baseOff',[g[0] for g in groups])+'\ndef originalSelector (i : Nat) := baseMaskRead (i / 32)\n'+old
    restored=geometry_rows(old,b,cnf)
    if restored!=rows[:b]:raise ValueError('geometric clauses mismatch')
    # Validate the output's physical IDs separately against the certified W93 source.
    registered=registered_path.read_text()
    if refs['physical']!=array(registered,'physical'):raise ValueError('physical atom list mismatch')
    def rebuilt(*_):return restored
    verify_direct.rule_rows=rebuilt
    verifier.rule_rows=rebuilt
    receipt=verifier.verify_w93(source_path,cnf,trace,c)
    ordered=verify_direct.ordered(source,len(rows)-b)
    mapping=lambda i:i//32*32
    rowFreq=Counter(i for h in ordered for i in h if i<b);extra=Counter()
    lits=verifier.local_rows(source,len(rows)-b)
    lh=Counter(i-b for h in ordered for i in h if i>=b)
    for j,l in enumerate(lits):
        if l is None:
            for i in ordered[j]:
                if i<b:extra[i]+=lh[j]+1
    def steps(counts):return sum(c*(selected[i]-selected[mapping(i)]) for i,c in counts.items())
    total=Counter({i:1 for i in range(b)})+rowFreq+extra
    return receipt|dict(packed_base_rows=b,packed_numeric_tables=6 if packed else 0,canonical_physical_atoms=len(refs['physical']),original_input_hint_visits=rowFreq.total(),additional_geometric_calls_from_omitted_rows=extra.total(),old_position_log2_recursion_depth_sum=steps(total),old_mask_clear_iteration_sum=sum(c*(i%32) for i,c in total.items()),reconstructed_literal_multisets_verified=True)
if __name__=='__main__':
    print(json.dumps(verify(*map(Path,sys.argv[1:])),indent=2))
