"""Check every native host against the independent projective construction and apply vetted unary exclusions."""
import argparse
import collections
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys
import tempfile

sys.dont_write_bytecode = True


def need(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def encode_mask(bits, count):
    return bits.to_bytes((count + 7)//8, 'little').hex()


def translated_groups(path, direct, direct_digest):
    if path is None:
        return {}, {}
    data = read(path)
    known = set(direct['excluded_short_directions']) | {1446}
    domain = direct['surviving_direct_directions']
    need(data['sample'] == 323 and data['direct_census_sha256'] == direct_digest and
         data['tested_direct_survivors'] == len(domain) and not data['host_assignments'],
         'Wrong translated-plane scan')
    immediate = collections.defaultdict(set)
    graph = {}
    found = []
    checked = {}
    for name in sorted(data['interval_sha256']):
        interval = path.with_name(name)
        need(digest(interval) == data['interval_sha256'][name], 'Changed plane interval')
        chunk = read(interval)
        need(chunk['sample'] == 323 and chunk['function'] == 'one_short_pass' and
             chunk['checker_sha256'] == data['checker_sha256'] and chunk['direct_census_sha256'] == direct_digest and
             chunk['source_commit'] == data['source_commit'] and not chunk['host_assignments'], 'Invalid checker provenance')
        lo, hi = chunk['input_indices_half_open']
        need(lo == len(found) and [r['short_assumed'] for r in chunk['cases']] == domain[lo:hi], 'Incorrect native input range')
        for row in chunk['cases']:
            d = row['short_assumed']
            rounds = row['rounds']
            outcome = row['outcome']
            implied = set(row['inferred_shorts'])
            found.append(d)
            graph[d] = implied
            need(rounds and all(r['status'] == 0 for r in rounds[:-1]), 'Incorrect class-closure round sequence')
            need(implied == {v for r in rounds for v in r.get('new_native_directions', [])}, 'Lost a directed implication')
            if outcome == 'TRANSLATED_PLANE_CONTRADICTION':
                need(rounds[-1]['status'] in (1,2,3,4) and len(rounds[-1]['witness']) == 7, 'Missing class witness')
                immediate['plane_class_contradiction'].add(d)
            elif outcome == 'FORCED_SHORT_CONTRADICTION':
                need(rounds[-1]['status'] == 0 and set(rounds[-1]['contradicts_previously_excluded_short']) == (implied & known) and
                     bool(implied & known), 'Missing predecessor obstruction')
                immediate['forced_short_contradiction'].add(d)
            else:
                need(outcome == 'SURVIVES_TRANSLATED_PLANE_SCREEN' and rounds[-1]['status'] == 0 and
                     not rounds[-1]['new_native_directions'] and not implied & known, 'Unknown class outcome')
        checked[name] = digest(interval)
    need(found == domain and len(found) == len(set(found)), 'Incomplete class scan')
    for ids in immediate.values():
        known |= ids
    propagated = set()
    for recorded in data['implication_propagation_rounds']:
        steps = sorted((d, min(to & known)) for d, to in graph.items() if d not in known and to & known)
        need(sorted(map(tuple, recorded)) == steps and steps, 'Propagation has a gap')
        new = {d for d,_ in steps}
        known.update(new)
        propagated.update(new)
    result = known & set(domain)
    need(not any(v & known for d,v in graph.items() if d not in known) and sorted(result) == data['additional_forbidden_shorts'] and
         sorted(set(domain)-known) == data['remaining_short_candidates'], 'Final unary contradiction set differs')
    return {'plane_class_contradiction':immediate['plane_class_contradiction'],
            'forced_short_contradiction':immediate['forced_short_contradiction'],
            'inferred_via_other_forbidden_direction':propagated}, {'compiled_checker_sha256':data['checker_sha256'],
            'translated_census_sha256':digest(path),'translated_interval_sha256':checked}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('canonical','geometry','direct','direct-host-census','output'):
        p.add_argument('--' + key, type=Path, required=True)
    p.add_argument('--translated', type=Path)
    a = p.parse_args()
    sys.path.insert(0, str(a.geometry.resolve()))
    import advance
    import verify_wide
    verify_wide.add = lru_cache(maxsize=65536)(verify_wide.add)
    verify_wide.sub = lru_cache(maxsize=65536)(verify_wide.sub)
    verify_wide.neg = lru_cache(maxsize=2187)(verify_wide.neg)
    verify_wide.line = lru_cache(maxsize=32768)(verify_wide.line)
    for op in ('add','sub','neg','line'):
        setattr(advance,op,getattr(verify_wide,op))

    src = runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'))
    model = src['make_base'](323)
    direct = read(a.direct)
    reference = read(a.direct_host_census)
    need(direct['sample'] == reference['sample'] == 323 and reference['signed_host_total'] == 167076 and
         sorted(direct['excluded_short_directions']) == sorted(reference['direct_directions']['oversized'] +
                                                               reference['direct_directions']['closed_small']),
         'Direct native hypotheses differ')
    oversized = set(reference['direct_directions']['oversized'])
    closed = set(reference['direct_directions']['closed_small'])
    propagated, later_origin = translated_groups(a.translated, direct, digest(a.direct))
    larger = set().union(*propagated.values())
    need(not (larger & (oversized | closed | {1446})), 'Older hypotheses appear as new results')
    previous_total = collections.Counter()
    aggregate = collections.Counter()
    rows = []
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)/'base.json'
        base.write_text(json.dumps(model))
        tools, inputs = src['options_after'](base, [])
        for orb in range(36):
            directions = sorted(inputs[orb], key=lambda r:(r[3],r[4]))
            original = reference['orbits'][orb]
            n = len(directions)
            need(original['orbit'] == orb and original['unsigned_geometries'] == n, 'Different orbit order')
            expected = {key: int.from_bytes(bytes.fromhex(s), 'little') for key,s in original['mask_hex'].items()}
            counts = collections.Counter()
            masks = collections.defaultdict(int)
            for ix, (_,_,_,v,aidx) in enumerate(directions):
                flag = 1 << ix
                seen = None
                for sa,sv in ((0,0),(0,1),(1,0),(1,1)):
                    host = {'orbit':orb,'vertex_a':tools['PG'][aidx],'vertex_v':tools['PG'][v],'signs':(sa,sv)}
                    D = advance.direct_table({},model['long_orbit_seeds'][orb],host)
                    shorts = frozenset(d for d,label in D.items() if label == 0 and d < verify_wide.neg(d))
                    need(len(shorts) == 4 and (seen is None or seen == shorts), 'Short geometry depends on orientation')
                    seen = shorts
                os, cs, old1 = bool(seen&oversized), bool(seen&closed), 1446 in seen
                old = old1 or {855,959} <= seen
                direct_union = os or cs
                unary = direct_union or old1
                before = unary or old
                original_flags = {'direct_oversized':os,'direct_closed_small':cs,'direct_union':direct_union,
                                  'historic_single_1446':old1,'all_111_single_directions':unary,'historic_448':old,
                                  'new_over_historic_448':before and not old,'excluded_all':before,'survives_all':not before}
                for key, truth in original_flags.items():
                    need(bool(expected[key] & flag) == truth, f'Physical mask mismatch at orbit {orb}, row {ix}, {key}')
                    if truth: previous_total[key] += 4
                future = bool(seen & larger)
                all_excluded = before or future
                cases = {k:bool(seen & s) for k,s in propagated.items()}
                cases.update({'prior_checked_filters':before,'additional_global_short_filter':future,'new_beyond_direct_and_history':future and not before,
                              'all_exclusions':all_excluded,'new_beyond_original_448':all_excluded and not old,'survives_all':not all_excluded})
                for key, yes in cases.items():
                    if yes:
                        masks[key] |= flag
                        counts[key] += 4
            aggregate.update(counts)
            row = {'orbit':orb,'unsigned_geometries':n,'signed_placements':4*n,'survives_all':counts['survives_all'],'excluded':counts['all_exclusions']}
            if propagated:
                row.update(signed_counts=dict(counts),mask_hex={k:encode_mask(m,n) for k,m in masks.items()})
            rows.append(row)
    need(dict((k,previous_total[k])for k in reference['signed_counts']) == reference['signed_counts'], 'Checked marginal totals differ')
    doc = {'sample':323,'canonical_source_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
           'physical_host_source_commit':'43632892ae860022331c6357198d9d4972ce89c4',
           'direct_proof_sha256':digest(a.direct),'independent_javascript_host_masks_sha256':digest(a.direct_host_census),
           'verified_signed_physical_tables':sum(r['signed_placements']for r in rows),
           'checked_direct_and_earlier_masks_per_unsigned_host':len(reference['orbits'][0]['mask_hex']),
           'final_counts':dict(aggregate),'wholly_exhausted_orbits':[r['orbit']for r in rows if not r['survives_all']],
           'global_only_forbidden_direction_classes':{k:sorted(v)for k,v in propagated.items()},
           'compiled_class_provenance':later_origin,'mask_encoding':reference['mask_encoding'],
           'per_orbit':rows,'ambient_completion_proved':False}
    a.output.write_text(json.dumps(doc,sort_keys=True,separators=(',',':'))+'\n')
    print('Reconstructed and checked',doc['verified_signed_physical_tables'],'signed physical tables.',doc['final_counts'])


if __name__ == '__main__':
    main()
