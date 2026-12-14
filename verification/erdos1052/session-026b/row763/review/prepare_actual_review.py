#!/usr/bin/env python3
"""Adapt the accepted row765 peer review to the actual observed row763 packet.

This only writes a reviewer source and exact change record. It does not run a
proof, artifact reader, download, or mutate Git.
"""
from pathlib import Path
import difflib, hashlib, json, re

ROOT = Path('/workspace/scratch/448e01ac7b0a/e1052-026b')
SOURCE = ROOT / 'review-765/actual-review.py'
DESTINATION = ROOT / 'review-763/actual-review.py'
old = SOURCE.read_text()
new = old
changes = []

def change(before, after):
    global new
    count = new.count(before)
    assert count, before
    changes.append({'old': before, 'new': after, 'occurrences': count})
    new = new.replace(before, after)

for before, after in [
    ('row765', 'row763'), ('Row765', 'Row763'), ('ROW765', 'ROW763'),
    ('review-765', 'review-763'), ('ExpectedTypes765', 'ExpectedTypes763'),
    ("trace['row']==765", "trace['row']==763"),
    ('49277660567', '49283135598'), ('151611956684', '151630824879'),
    ('453487008', '453521597'),
    ('2ba1e51cc184a2efa8ecc9ab2a267b3e158d532d', '8a95e2db4a4b54c1aa452caeaf20dfd7c49f26b1'),
    ('afc4b5c6548fec0c3ce819de850e7b0b280c6b59', '6a3db19f70d860def7684ef3c69124f129d000bc'),
    ('67392b6362d3415c64b023efec1199f84ac80766', 'e153455f698f1f335c8d855f19168fd661807472'),
    ('51dc663efd59a08283aa81890889fff1f8e10d61', '305439ed2ffc167d2a14e700c1ca23152123c00b'),
    ('16747961166', '16750165945'), ('15331033', '15639971'),
    ('7626122', '7780725'), ('34931346', '35760716'),
    ('76f1d4b46550c212eafeaf9409b28cfa9db7fbb299ce4a6b78203c889597f030',
     '65dcc288aae9b244d424616b62745f27f9a7973c91251a44a0c99dbd83b466bc'),
    ('4dade6a110d4612c0d4201f943654ca779400223690c6976ab325bab7e5f117b',
     '111ed1dea45de23341e15112469c65aa2901e351f60d0f639b1e1c796fd9d5b0'),
    ('1c52d0611cf0d8fa39d673dc8f104bd2c4358752eec2cd72301433ea7d953787',
     'e9ccd71be298bd5bbd64694e3eb3927f40d6115488473ffd2469a574bab734c1'),
    ('c4693d694827d92c8f1104c60363ea7e230ed233', 'aba1cd920469f20e4c69d5fef792f868c2bf4234'),
    ("core['checks_passed']==101", "core['checks_passed']==123"),
    ('Independent101-check', 'Independent123-check'),
    ('frozen1c52 reader', 'frozen e9ccd71b reader'),
    ('5749', '7229'), ('[96]', '[152]'), ("trace['position']==96", "trace['position']==152"),
    ("'table_index':96", "'table_index':152"),
    ("trace['cutoff']==2**42", "trace['cutoff']==2**49"),
    ("'cutoff_exponent':42", "'cutoff_exponent':49"),
    ('cutoff42/', 'cutoff49/'), ('1120', '1131'),
]:
    change(before, after)

change("need(trace['cursors'][35][1]==0 and len(trace['cursors'][35][0])==4 and trace['cursors'][36]==[[],0],'Cursor35 zero-code/nonempty pending is processed to full terminal36')",
       "need(trace['cursors'][35][1]==28277924572 and len(trace['cursors'][35][0])==2 and trace['cursors'][36]==[[],0] and all(c[1]!=0 for c in trace['cursors'][:-1]),'Actual cursor35 positive code/two pending becomes terminal36; no nonterminal code-zero boundary')")
change("'critical_terminal_boundary':{'cursor35':{'code':0,'pending_items':4},'cursor36':[[],0],'extra_segment_required':True}",
       "'critical_terminal_boundary':{'cursor35':{'code':28277924572,'pending_items':2},'cursor36':[[],0],'nonterminal_code_zero_boundaries':[],'segments_beyond_encoded_minimum':0}")
change("out.write_bytes(b);print(", "assert not out.exists(), 'Review output already exists';out.open('xb').write(b);print(")

# Known original literal identities must be replaced only where intended;
# no stale certificate/base/index/claim/reader binding may survive.
assert '5749' not in new and '[96]' not in new and 'row765' not in new
compile(new, str(DESTINATION), 'exec')
assert not DESTINATION.exists()
DESTINATION.write_text(new)
record = {
    'status': 'ACTUAL_ROW763_REVIEWER_PREPARED_NOT_EXECUTED',
    'source': {'path': str(SOURCE), 'bytes': len(SOURCE.read_bytes()),
               'sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest()},
    'destination': {'path': str(DESTINATION), 'bytes': len(DESTINATION.read_bytes()),
                    'sha256': hashlib.sha256(DESTINATION.read_bytes()).hexdigest()},
    'changes': changes,
    'actual_trace': {'bytes': 77050,
                     'sha256': '42fb5712dce13112bc0fea7235d2c2a18546f71d00dd16797fc4b51e6d33a744',
                     'segments': 36, 'cursor35_code': 28277924572, 'cursor35_pending': 2,
                     'terminal_cursor36': [[], 0], 'nonterminal_code_zero_boundaries': []},
    'native_or_reader_execution': False,
}
(DESTINATION.parent / 'actual-review-adaptation.json').write_text(json.dumps(record, indent=2) + '\n')
(DESTINATION.parent / 'actual-review-parameter-delta.patch').write_text(''.join(difflib.unified_diff(
    old.splitlines(True), new.splitlines(True), fromfile=str(SOURCE), tofile=str(DESTINATION))))
print(json.dumps(record['destination']))
