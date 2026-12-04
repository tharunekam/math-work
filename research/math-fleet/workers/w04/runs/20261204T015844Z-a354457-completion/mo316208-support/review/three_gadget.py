"""Exact independent audit of the C181 F82/R87/F8 and F82/R87/F9 prefixes."""

import json
from reciprocal_obstruction import BULK,is_zero_function,source_data
from reconstruct_general import residues


def instance(last=9):
    src,_,_=source_data();shift=lambda u:u+104 if u>=0 else u
    groups=[[(82,-52),(160,108),(4,56)],[(-46,87),(110,156),(64,18)],
            [(last,-2),(last+3,last+1),(last-3,last-1)]]
    fixed=[(shift(a),shift(b)) for a,b in src]+[e for g in groups for e in g]
    roof=186;threshold=max(187,181-min(min(e) for e in BULK));D=max(abs(a-b) for a,b in BULK);cut=threshold+8*D
    direction={(181-a)%8:a-b for a,b in BULK};drifts=[];unseen=set(direction)
    while unseen:
        z=min(unseen);v=z;word=[]
        while v%8 in unseen:
            unseen.remove(v%8);word.append(v%8);v+=direction[v%8]
        assert v%8==z and v!=z;drifts.append({'residues':word,'drift':v-z})
    bulk=[(181+8*j-a,181+8*j-b) for j in range((cut-181+max(max(e) for e in BULK))//8+1)
          for a,b in BULK if max(181+8*j-a,181+8*j-b)<cut]
    graph=bulk+fixed;succ=dict(graph);seen=set();cycles=[]
    assert len(succ)==len(graph)==len(set(succ.values()))
    for v in succ:
        path={}
        while v in succ and v not in seen:
            path[v]=len(path);seen.add(v);v=succ[v]
        if v in path:cycles.append(list(path)[path[v]:])
    O=set(range(roof+1))-set(succ);I=set(range(roof+1))-set(succ.values());assert 131 in O and 143 in I
    even=lambda xs:sum(u%2==0 for u in xs);eo=even(O)-even(I)
    rec={'C':181,'last_center':last,'source':143,'sink':131,'fixed_cap_arcs':len(fixed),'groups':groups,
         'individual_zero':all(not residues(g) and is_zero_function(g) for g in groups),
         'full_prefix_zero':not residues(fixed) and is_zero_function(fixed),'degree_unique':True,
         'pure_tail_threshold':threshold,'max_bulk_jump':D,'cycle_cutoff':cut,'drifts':drifts,
         'finite_checked_arcs':len(graph),'detected_cycles':cycles,'free_out':sorted(O),'free_in':sorted(I),
         'even_out_minus_even_in':eo,'endpoint_adjusted_even_difference':even(O-{131})-even(I-{143}),
         'neutral_hh_endpoint_possible_mod4':(even(O-{131})-even(I-{143}))%4==0,
         'low_in':sorted(-b for a,b in fixed if b<0),'low_out':sorted(-a for a,b in fixed if a<0),
         'needed_HH':len(O)-1,'asymmetric_out_after_endpoints':sorted((O-{131})-(I-{143})),
         'asymmetric_in_after_endpoints':sorted((I-{143})-(O-{131}))}
    assert rec['individual_zero'] and rec['full_prefix_zero'] and not cycles
    return rec,fixed,bulk


if __name__=='__main__':
    print(json.dumps({'scope':'Independent upper prefix and infinite tail compatibility; completion still requires resolving the named high slots.',
          'tail_argument':'Any vertex at least cutoff is above the pure period-8 tail threshold even after 8 maximal jumps in either direction. A residue cycle has nonzero drift, and can be followed unboundedly far upward in its drift direction. Hence such a vertex cannot belong to a finite directed cycle.',
          'instances':[instance(u)[0] for u in (8,9)]},indent=2))
