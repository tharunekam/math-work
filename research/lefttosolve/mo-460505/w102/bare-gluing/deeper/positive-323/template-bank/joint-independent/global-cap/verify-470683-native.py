"""Verify every 470,683-cell native classification using the original Python construction."""
import argparse
import base64
import hashlib
import json
import runpy
import tempfile
import zlib
from collections import Counter
from pathlib import Path

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('pos', 'canonical', 'physical', 'prior_masks', 'current_masks', 'frontier', 'clauses', 'output'):
        parser.add_argument('--'+name, type=Path, required=True)
    args = parser.parse_args()
    g = runpy.run_path(str(args.physical))
    read, arms, neg, val = (g[k] for k in ('read', 'arms', 'neg', 'val'))
    _, before, arrows = g['build_files'](args.pos)
    short = args.pos/'short-domain'
    p = args.pos/'nonvector-plane-1'/'native-pair-census'/'pencil-41'
    V = 2187
    previous = bytearray(x|y for x,y in zip(before,g['blob'](read(short/'general-pair-forbidden-sums.json'))))
    def commit_orbits(mask, axis, sums):
        for t in sums:
            for d in arms(axis,t):
                i = V*d+t
                mask[i//8] |= 1 << (i % 8)
    original = read(p/'fragment-intersections.json')['new_excluded']+read(p/'four-vector-planes.json')['added_excluded_values']+[read(p/'rank-seven-1775.json')['conditional_signed_sum'][1]]
    commit_orbits(previous,41,original)
    assert hashlib.sha256(previous).hexdigest() == '4175352d65ff12fbcff83540ee40b2b02b0832cbd8a4273046a71cd53525d7f8'
    delta = bytearray(g['blob'](read(short/'general-pairs-second-forbidden-sums.json')))
    assert not any(x&y for x,y in zip(previous,delta))
    commit_orbits(delta,41,[409,670,791,1695,1711,1935])
    current = bytes(x|y for x,y in zip(previous,delta))
    assert hashlib.sha256(current).hexdigest() == '6c0b7f64c4996cdefea2692021364089b0249015ac7cb0acd9acc318a7964bba'
    prior = read(args.prior_masks)['per_support']
    expected = read(args.current_masks)['per_support']
    extra = {(row['support'],row['signed_id']):row['forced_signed_orbits'] for row in read(args.frontier)['follow']}
    bare = dict(read(args.frontier)['bare'])
    clauses = [frozenset(map(tuple,r['required_extra_projective_defects'])) for r in read(args.clauses)['clauses']] + [frozenset({(152,892),(275,0)})]
    assert len(clauses) == len(set(clauses)) == 19
    driver = runpy.run_path(str(args.canonical/'screen-one-bose-orbit.py'))
    with tempfile.TemporaryDirectory() as tmp:
        fname = Path(tmp)/'base.json'
        fname.write_text(json.dumps(driver['make_base'](323)))
        geom,all_choices = driver['options_after'](fname,[])
    pg = [sum(c*3**(6-i) for i,c in enumerate(x)) for x in geom['PG']]
    def bits(row):
        return {k:zlib.decompress(base64.b64decode(v)) for k,v in row['bitmaps'].items()}
    per,total = [],Counter()
    for i,opts in sorted(all_choices.items()):
        tested = Counter()
        old,want = bits(prior[i]),bits(expected[i])
        axis = pg[geom['holes'][i]]
        for j,(_,shape,_,v_idx,a_idx) in enumerate(sorted(opts,key=lambda q:q[3:])):
            a,v = pg[a_idx],pg[v_idx]
            shorts = {(pg[d],0) for d in geom['names'](shape)}
            for k in range(4):
                bit = 4*j+k
                t,s = neg[a] if k//2 else a,neg[v] if k%2 else v
                original = shorts|{(d,t) for d in arms(axis,t)}|{(d,s) for d in arms(a,s)}
                more, pending = set(), [cell for cell in original if cell in arrows]
                for source in pending:
                    for r,u in arrows[source]:
                        if bare.get(r) == u: continue
                        for d in arms(r,u):
                            consequence = (d,u)
                            if consequence not in original and consequence not in more:
                                more.add(consequence)
                                if consequence in arrows: pending.append(consequence)
                if val(old['final439344'],bit):
                    checked = {(d,t) for r,t in extra.get((i,bit+1),[]) for d in arms(r,t)}
                    assert more == checked, (i,bit+1,more,checked)
                all_facts = original|more
                direct = any(val(current,d*V+t) for d,t in original)
                added = any(val(delta,d*V+t) for d,t in original)
                before_rules = bool(val(old['final439344'],bit)) and not any(val(current,d*V+t) for d,t in all_facts)
                initial_clause = any(c<=original for c in clauses)
                active_clause = any(c<=all_facts for c in clauses)
                live = before_rules and not active_clause
                fields = {'raw_direct':direct,'raw_added_mask':added,'raw_clause_direct':initial_clause,
                          'raw_clause_after_implications':active_clause,'live_before_new_clauses':before_rules,
                          'live_after_all':live,'live_dormant':live and not more,'live_with_inferred_orbits':live and bool(more)}
                for key,b in fields.items():
                    if bool(val(want[key],bit)) != b: raise ValueError((i,bit+1,key,b))
                    if b: tested[key] += 1
                tested['all'] += 1
        per.append(dict(tested))
        total.update(tested)
    assert (total['all'],total['live_after_all'],total['live_dormant']) == (167076,72132,71617)
    out = {'sample':323,'canonical_base':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
           'independent_totals':dict(total),'per_support':per,'all_eight_fields_checked_on_every_id':True,
           'compared_mask_sha256':hashlib.sha256(args.current_masks.read_bytes()).hexdigest(),'ambient_solution':False}
    args.output.write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')
    print(dict(total))
if __name__=='__main__':
    main()
