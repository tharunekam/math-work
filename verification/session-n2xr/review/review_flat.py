from pathlib import Path
import re, json, hashlib, sys

b = Path('math-work/lemmas/E64ParentN2xr/engineering')
candidate = sys.argv[1] if len(sys.argv) > 1 else 'ParentCandidateV3.lean'
m = json.loads((b/'packed-flat-manifest.json').read_text())
o = json.loads((b/'packed-certificate-manifest.json').read_text())
c = (b/candidate).read_text()
h = (b/'inputs/H2.lean').read_text()
q = (b/'PackedFlatEqualities.lean').read_text()
qr = json.loads((b/'packed-flat-equalities-receipt.json').read_text())

def sha(s):
    return hashlib.sha256(s.encode() if isinstance(s, str) else s).hexdigest()

assert sha(h) == m['source_h2']['sha256']
assert sha(q) == qr['source_sha256']
assert qr['exit_code'] == 0
calls = list(re.finditer(r'\bJr\s+0\s*\[([^\[\]]*)\]', c))
assert len(calls) == 99
qs = list(re.finditer(r'theorem packedFlatIdentity(\d+)\s*:\s*\(Jr\s+0\s*\[([^\[\]]*)\]\)\s*=\s*(0x[0-9a-fA-F]+)\s*:=\s*by decide\s*\+kernel', q))
assert len(qs) == 113, len(qs)
assert re.sub(r'\s', '', m['decoder']) == re.sub(r'\s', '', c[c.index('private def Jr'):c.index('open Finset')])
assert m['decoder'] in q
orig_tokens = re.findall(r'0x[0-9a-fA-F]+', h)
candidate_hex = re.findall(r'0x[0-9a-fA-F]+', c)

def parse(x):
    a = x.split(',')
    assert all(re.fullmatch(r'\s*(0x[0-9a-fA-F]+|\d+)\s*', v) for v in a)
    r = [int(v.strip(), 0) for v in a]
    assert len(r) % 2 == 0
    return list(zip(r[::2], r[1::2]))

rows = []
ci = tc = rc = lc = bitscount = 0
for i, (e, oe, qe) in enumerate(zip(m['entries'], o['entries'], qs)):
    assert e['original'] == oe['original'] == qe[3]
    assert int(qe[1]) == i
    assert orig_tokens.count(e['original']) == 1
    em = re.fullmatch(r'Jr\s+0\s*\[(.*)\]', e['expr'])
    assert em
    ops = parse(em[1])
    assert ops == parse(qe[2])
    packedops = [(x['tag'], int(x['value'], 16) if x['kind'] == 'marked_literal' else x['value']) for x in e['ops']]
    assert packedops == ops
    n = 0
    bitstr = ''
    refs = lits = 0
    for j, ((tag, val), old) in enumerate(zip(ops, oe['ops'])):
        if tag == 0:
            assert val > 1
            k = val.bit_length() - 1
            v = val % (1 << k)
            assert old['kind'] == 'lit' and old['len'] == k and int(old['hex'], 16) == v
            chunk = bin(v)[2:].zfill(k)
            increment = v
            lits += 1
        else:
            k = tag
            d = val
            assert 1 <= k <= d <= len(bitstr), (i, j, k, d, len(bitstr))
            assert old['kind'] == 'ref' and old['len'] == k and old['distance'] == d
            chunk = bitstr[len(bitstr)-d:len(bitstr)-d+k]
            increment = (n >> (d-k)) % (1 << k)
            assert increment == int(chunk, 2)
            refs += 1
        n = (n << k) + increment
        bitstr += chunk
    assert len(ops) == len(oe['ops'])
    assert n == int(e['original'], 16) and bitstr == bin(n)[2:]
    if e['used']:
        cm = calls[ci]
        assert parse(cm[1]) == ops
        line = c[:cm.start()].count('\n') + 1
        ci += 1
        assert len(e['expr']) + 2 < len(e['original'])
    else:
        assert candidate_hex.count(e['original']) == 1
        line = c[:c.index(e['original'])].count('\n') + 1
    rows.append({'entry': i, 'used': e['used'], 'candidate_line': line, 'original_sha256': sha(e['original']), 'original_source_line': h[:h.index(e['original'])].count('\n')+1, 'flat_pairs': len(ops), 'literal_pairs': lits, 'copy_pairs': refs, 'bits': len(bitstr), 'native_arithmetic_equal': True, 'independent_bitstring_equal': True, 'equals_original_and_triples': True, 'exact_equality_source_bound': True, 'candidate_occurrence_exact': True})
    tc += len(ops)
    rc += refs
    lc += lits
    bitscount += len(bitstr)
assert ci == 99
report = {'candidate_file': candidate, 'candidate_sha256': sha(c), 'candidate_bytes': len(c.encode()), 'flat_manifest_sha256': sha((b/'packed-flat-manifest.json').read_bytes()), 'equalities_source_sha256': sha(q), 'equalities_receipt_source_hash_match': True, 'source_h2_sha256': sha(h), 'source_count': 113, 'candidate_encoded_count': 99, 'candidate_original_count': 14, 'flat_pair_count': tc, 'literal_pairs': lc, 'copy_pairs': rc, 'total_bits': bitscount, 'numeric_review': 'PASS exact original values, manifest identities, equality-source bindings, candidate occurrences', 'full_parent_lean_acceptance': False, 'entries': rows}
out = Path('e64-common-review') / (Path(candidate).stem + '-numeric-review.json')
out.write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k != 'entries'}, indent=2))
