"""Independently verify the support-19/support-24 direct signed trace census.

Run from a checkout with all files, passing the W102 short-domain directory, then
the packed native-59984-physical.json. An optional third argument gives a local
workspace containing roster.json, direct-*.json, verify-first-59.py,
fixed-host-quotient.json, and the four bare-physical-flags-*.json files.
"""
from pathlib import Path
import base64
import hashlib
import json
import runpy
import sys
import zlib


def main():
    sd = Path(sys.argv[1])
    bank_path = Path(sys.argv[2])
    repo = sd/'direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth'
    if len(sys.argv) > 3:
        work = Path(sys.argv[3])
        source_path = work/'fixed-host-quotient.json'
        flags_dir = work
        helper_path = work/'verify-first-59.py'
    else:
        work = repo/'pair19-24'
        source_path = sd/'direction-33-native/fixed-host-quotient.json'
        flags_dir = sd
        helper_path = repo/'verify-first-59.py'
    tools = runpy.run_path(str(helper_path))
    load = tools['load']
    roster = load(work/'roster.json')
    assert [r['id'] for r in roster['roots']] == sorted([r['id'] for r in roster['roots']])
    ordered = [(('7:1351',f'24:{r["id"]}',f'19:{id19}'),world) for r in roster['roots'] for world,id19 in r['worlds']]
    assert len(ordered) == len(set(ordered)) == roster['remaining_pair_count'] == 1201
    bank = tools['native_rows'](load(bank_path), roster['native_tables'])
    assert bank == roster['native_tables']
    bare = tools['bare_table'](load(source_path)['catalogue'])
    flags = bytearray(3481*2187)
    for k in [0,1150,2300,3450]:
        part = load(flags_dir/f'bare-physical-flags-{k}.json')
        b = zlib.decompress(base64.b64decode(part['flags_zlib_base64'],validate=True))
        assert hashlib.sha256(b).hexdigest() == part['sha256']
        flags[k*2187:k*2187+len(b)] = b
    assert hashlib.sha256(flags).hexdigest() == 'ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0'
    counts = {}
    surviving = []
    consumed = 0
    steps = 0
    for path in sorted(work.glob('direct-[0-9][0-9][0-9][0-9].json')):
        block = load(path)
        assert block['source'] == '755ef38b69213247510a7a2ee2392cc71de06746'
        assert block['start'] == consumed and block['end'] - consumed == len(block['records'])
        assert ordered[consumed:block['end']] == [(tuple(r['keys']),r['world']) for r in block['records']]
        for r in block['records']:
            proof = r['record']
            if proof['status'] == 'disagree':
                d,t,u = proof['conflict']
                check = {'reason':{'kind':'disagree','d':d,'values':[t,u]},'proof':None}
            else:
                check = {'reason':None,'proof':proof}
            status,n = tools['replay'](check,[bank[k] for k in r['keys']],bare,flags)
            counts[status] = counts.get(status,0)+1
            steps += n
            if status=='unclassified':
                surviving.append([r['world'],int(r['keys'][1].split(':')[1])])
        consumed = block['end']
    assert consumed == len(ordered)
    print(json.dumps({'checked':consumed, 'results':counts, 'signed_joins':steps,
                      'open_pairs':len(surviving),
                      'live_support19_worlds':len(set(w for w,r in surviving)),
                      'live_support24_rows':len(set(r for w,r in surviving)),
                      'surviving_ordered_sha256':hashlib.sha256(json.dumps(surviving,separators=(',',':')).encode()).hexdigest()},
                     sort_keys=True))


if __name__ == '__main__':
    main()
