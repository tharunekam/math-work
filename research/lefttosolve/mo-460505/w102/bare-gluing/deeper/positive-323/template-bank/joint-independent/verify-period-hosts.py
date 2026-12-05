"""Apply physically replayed affine-period obstructions to native hosts, retaining class-screen overlap."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys
import tempfile

sys.dont_write_bytecode = True


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(p):
    return json.loads(p.read_bytes())


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def mask(bits, n):
    return bits.to_bytes((n + 7)//8, 'little').hex()


def replay_trace(record, bare, nonshort, add, neg, sub):
    d = record['proved_nonshort_direction']
    need(record['sample'] == 323 and record['ambient_completion_proved'] is False and
         record['source_commit'] == 'b64214ec2bc8459016e98b38bdd3a4be5cb333ce' and
         set(map(tuple,record['additional_assumed_defects'])) == {(d,0),(neg(d),0)} and d < neg(d) and
         d not in bare and neg(d) not in bare, 'Wrong single-short hypothesis')
    table = dict(bare)
    table[d] = table[neg(d)] = 0
    trace = record['witness']
    seed = trace['seed']
    points = set(seed)
    need(len(points) == len(seed) == 3 and all(isinstance(p,int) and 0 <= p < 2187 for p in seed), 'Malformed initial seed')
    seed_sum = add(seed[0], add(seed[1],seed[2]))
    def represented(v):
        return min(v,neg(v))
    def mismatch(x,y):
        delta = sub(x,y)
        return delta in table and table[delta] != seed_sum
    need(any(mismatch(x,y) for x in seed for y in seed if x!=y) or
         (seed_sum == 0 and represented(sub(seed[0],seed[1])) in nonshort), 'No initial noncollinearity witness')
    predicates = list(trace['period_basis'])
    periods = {0}
    used = 0
    count = Counter()
    for index, op in enumerate(trace['steps']):
        while used < len(predicates) and predicates[used][4] == index:
            direction, x, y, z, _ = predicates[used]
            need(direction == represented(direction) and direction in nonshort and
                 {x,y,z} == {x,add(x,direction),sub(x,direction)} and {x,y,z} <= points,
                 'The affine cycle does not prove that translation fixes this plane')
            old = set(periods)
            periods |= {add(u,direction) for u in old} | {sub(u,direction) for u in old}
            used += 1
        tag,x,y,z = op
        need(x in points and z not in points, 'Invalid hull step')
        if tag == 0:
            delta = sub(x,y)
            need(y in points and x != y and delta in table and z == sub(table[delta],add(x,y)), 'Unknown Steiner edge')
            count['steiner_join'] += 1
        else:
            need(tag == 1 and y in periods and z == add(x,y), 'Unjustified translated point')
            count['period_translation'] += 1
        points.add(z)
    need(used == len(predicates) and len(points) == trace['size'], 'Incomplete period trace')
    if trace['code'] == 1:
        need(len(points) >= 28, 'Hull within its upper bound')
    else:
        need(trace['code'] == 2 and 3 < len(points) < 27, 'Invalid closed-hull classification')
        ordered = sorted(points)
        for j,x in enumerate(ordered):
            for y in ordered[:j]:
                delta = sub(x,y)
                need(delta in table and sub(table[delta],add(x,y)) in points, 'Unverified closed hull')
                count['mandatory_closed_pairs'] += 1
    return d, dict(count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('canonical','geometry','direct','direct-hosts','output'):
        parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--translated',type=Path)
    parser.add_argument('--period',type=Path,nargs='+',required=True)
    args = parser.parse_args()
    sys.path.insert(0,str(args.geometry.resolve()))
    import advance
    import verify_wide
    verify_wide.add = lru_cache(maxsize=65536)(verify_wide.add)
    verify_wide.sub = lru_cache(maxsize=65536)(verify_wide.sub)
    verify_wide.neg = lru_cache(maxsize=2187)(verify_wide.neg)
    verify_wide.line = lru_cache(maxsize=32768)(verify_wide.line)
    for op in ('add','sub','neg','line'):
        setattr(advance,op,getattr(verify_wide,op))

    source = runpy.run_path(str(args.canonical/'screen-one-bose-orbit.py'))
    model = source['make_base'](323)
    base = verify_wide.source_table(args.canonical,323)
    control = runpy.run_path(str(Path(__file__).resolve().with_name('check-native-host-masks.py')))
    direct = read(args.direct)
    previous = read(args.direct_hosts)
    need(digest(args.direct_hosts) == 'baa1dc01144a2d673572d1224cdc664d37a198213c11c70069443266651368a7',
         'Unexpected baseline masks')
    known = set(direct['excluded_short_directions']) | {1446}
    groups, provenance = control['translated_groups'](args.translated,direct,digest(args.direct))
    class_dirs = set().union(*groups.values())
    period = set()
    validated = {}
    for file in args.period:
        record = read(file)
        d, counts = replay_trace(record,base,known | period,verify_wide.add,verify_wide.neg,verify_wide.sub)
        need(d not in period, 'Duplicate period obstruction')
        period.add(d)
        validated[str(d)] = {'trace_sha256':digest(file),'verified_steps':counts}
    # A class scan may imply an additional stabilizer-proved nonshort. Repeated
    # application of those recorded implications is sound on any completion.
    inferred = {}
    if args.translated:
        implications = {}
        root = read(args.translated)
        for fname in root['interval_sha256']:
            for row in read(args.translated.with_name(fname))['cases']:
                implications[row['short_assumed']] = set(row['inferred_shorts'])
        marked = known | period | class_dirs
        while True:
            nexts = {d:min(deps & marked) for d,deps in implications.items() if d not in marked and deps & marked}
            if not nexts:
                break
            inferred.update(nexts)
            marked.update(nexts)

    labels = ['old_direct_and_sparse','affine_period','period_new_at_direct_stage','translated_plane',
              'period_new_over_direct_and_classes','further_implication','all_exclusions','new_over_original_448','survives_all']
    full = {k:0 for k in labels}
    orbits = []
    with tempfile.TemporaryDirectory() as tmp:
        bf = Path(tmp)/'base.json'
        bf.write_text(json.dumps(model))
        g, choices = source['options_after'](bf,[])
        for orbit in range(36):
            records = sorted(choices[orbit],key=lambda z:(z[3],z[4]))
            ref = previous['orbits'][orbit]
            baseline = int.from_bytes(bytes.fromhex(ref['mask_hex']['excluded_all']),'little')
            old448 = int.from_bytes(bytes.fromhex(ref['mask_hex']['historic_448']),'little')
            need(len(records)==ref['unsigned_geometries'],'Different ordered orbit')
            bits = {k:0 for k in labels}
            for j,(_,_,_,v,a) in enumerate(records):
                stem = {'orbit':orbit,'signs':(0,0),'vertex_v':g['PG'][v],'vertex_a':g['PG'][a]}
                D = advance.direct_table({},model['long_orbit_seeds'][orbit],stem)
                shorts = {k for k,t in D.items() if t==0 and k<verify_wide.neg(k)}
                bit = 1 << j
                prior = bool(baseline & bit)
                need(len(shorts)==4 and prior == (bool(shorts & known) or {855,959} <= shorts),'Baseline differs physically')
                per = bool(shorts & period)
                cls = bool(shorts & class_dirs)
                extra = bool(shorts & inferred.keys())
                all_excluded = prior or per or cls or extra
                conditions = [prior,per,per and not prior,cls,per and not (prior or cls),extra,all_excluded,
                              all_excluded and not (old448 & bit),not all_excluded]
                for k,yes in zip(labels,conditions):
                    if yes:
                        bits[k] |= bit
            counts = {k:4*v.bit_count() for k,v in bits.items()}
            orbits.append({'orbit':orbit,'unsigned_geometries':len(records),'signed_counts':counts,
                           'mask_hex':{k:mask(n,len(records)) for k,n in bits.items()}})
            for k,n in counts.items():
                full[k]+=n
    need(full['all_exclusions']+full['survives_all']==167076,'Incomplete domains')
    doc = {'sample':323,'canonical_source_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
           'geometry_source_commit':'43632892ae860022331c6357198d9d4972ce89c4','direct_host_masks_sha256':digest(args.direct_hosts),
           'direct_census_sha256':digest(args.direct),'class_census':provenance,
           'compiled_translated_direction_classes':{k:sorted(xs) for k,xs in groups.items()},
           'checked_period_traces':validated,'further_compiled_implications_to_period_obstructions':inferred,
           'distinct_covered_impossible_short_directions':len(known|class_dirs|period|set(inferred)),
           'signed_counts':full,'fully_exhausted_orbits':[r['orbit'] for r in orbits if not r['signed_counts']['survives_all']],
           'mask_encoding':previous['mask_encoding'],'orbits':orbits,'ambient_completion_proved':False}
    args.output.write_text(json.dumps(doc,sort_keys=True,separators=(',',':'))+'\n')
    print('Checked period sources',sorted(period),'and compiled classes',len(class_dirs),'further implications',len(inferred),full)


if __name__=='__main__':
    main()
