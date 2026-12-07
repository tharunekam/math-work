"""Verify the two final fourth-host contradictions and their physical flag provenance."""
from pathlib import Path
import base64
import hashlib
import json
import runpy
import sys
import zlib

tools = runpy.run_path(str(Path(__file__).with_name('verify-first-59.py')))
load, add, axis, canonical, bare_table, opp = [tools[k] for k in
    ('load', 'add', 'axis', 'canonical', 'bare_table', 'opp')]


def digest(b):
    return hashlib.sha256(b).hexdigest()


def deltas(flags, payload, signed):
    number = 0
    scale = 1
    pos = -1
    for b in base64.b64decode(payload, validate=True):
        number += (b & 127)*scale
        if b & 128:
            scale *= 128
            continue
        pos += 1 + (number//2 if signed else number)
        assert flags[pos] == 0
        flags[pos] = 1+number%2 if signed else 2
        number,scale = 0,1
    assert scale == 1


def main():
    # Final result, direct 59, roster, catalogue, bare directory, overlay, first delta, augmented delta.
    assert len(sys.argv) == 9
    packet, part, roster, catalog = map(load, sys.argv[1:5])
    root = Path(sys.argv[5])
    overlay, first, second = map(load, sys.argv[6:])
    flags = bytearray(3481*2187)
    for start, hashed in part['bare_flag_shas']:
        s = load(root / f'bare-physical-flags-{start}.json')
        x = zlib.decompress(base64.b64decode(s['flags_zlib_base64'],validate=True))
        assert digest(x) == hashed and len(x) == s['planes']*2187
        flags[start*2187:start*2187+len(x)] = x
    assert digest(flags) == first['bare_shard_aggregate_sha256']
    initial = bytes(flags)
    for i in overlay['new_exterior_indices']:
        assert flags[i] != 1
        flags[i] = 2
    deltas(flags, first['delta_base64'], True)
    assert digest(flags) == first['flags_sha256']
    deltas(flags, second['result']['ordered_new_exteriors_base64'], False)
    assert digest(flags) == '794bf483ceee6e7655a63f9201e4be6bfa748c64f5e450464b0c074092e61954'
    bare = bare_table(catalog['catalogue'])
    still = {(r['world'],tuple(r['keys'])) for r in part['records'] if r['proof'] is not None
             and r['proof']['status'] == 'no_direct_contradiction'}
    assert still == {(r['world'],tuple(r['keys'])) for r in packet['final_twos']}
    results = []
    for r in packet['final_twos']:
        w = r['witness']
        native = {canonical(d,t) for k in r['keys'] for d,t in roster['native_tables'][k]}
        assumptions = w.get('condition',w.get('families'))
        assert all(canonical(d,t) in native for d,t in assumptions)
        signed = dict(bare)
        for d,t in assumptions:
            for a in {d,axis(d,t),axis(d,opp[t])}:
                assert signed.setdefault(a,t) == t
        known = set()
        n = 0
        base_count = 0
        archive = initial if r['initial_membership'] == 'bare' else flags
        if archive is flags:
            assert '7:1351' in r['keys'] and [1297,33] in roster['native_tables']['7:1351']
            assert w['conditional_flags'] == digest(archive)
        for tr in w['physical_trace']:
            f = tr['fragment']
            for kind,*q in tr['trace']:
                if kind == 'base':
                    ff,x,s = q
                    assert f == ff and s in (1,2) and archive[f*2187+x] == s
                    base_count += 1
                else:
                    x,y,d,t,z = q
                    s = {'inside':1,'outside':2}[kind]
                    assert (f,x,1) in known and (f,y,s) in known
                    assert len({x,y,z}) == 3 and axis(x,y) == d and signed[d] == t == add(x,add(y,z))
                    x = z
                    n += 1
                known.add((f,x,s))
            assert all((f,x,s) in known for x,s in tr['targets'])
        if r['geometry'] == 'distinct_planes_four_common':
            a,b = [tr['fragment'] for tr in w['physical_trace']]
            h,u,C = w['translation'],w['distinguishing'],w['common']
            assert len(set(C)) == len(C) == 4
            assert all((a,x,1) in known and (b,add(x,h),1) in known for x in C)
            assert (a,u,1) in known and (b,add(u,h),2) in known
        else:
            assert r['geometry'] == 'in_and_out'
            assert any(s==1 and (f,x,2) in known for f,x,s in known)
        results.append({'world':r['world'],'terminal':r['geometry'],'fixed_families':assumptions,
                        'joins':n,'base_membership_facts':base_count})
    print(json.dumps({'results':results,'unresolved':0},sort_keys=True))


if __name__ == '__main__':
    main()
