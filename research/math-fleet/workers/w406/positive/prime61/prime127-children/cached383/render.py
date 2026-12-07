"""Reuse the checked proper-factor lookup in the complete prime-383 certificate."""

import hashlib
import json
from pathlib import Path
import re


root = Path(__file__).resolve().parent
original = (root / 'Prime383.lean').read_text()
donor = (root.parent / 'support-uniqueness/SupportElidedFactored.lean').read_text()


def blob(text):
    data = text.encode()
    return hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()


assert blob(original) == '98325822d81fde905f3e518f45c094b579e08970'
assert blob(donor) == '4a8faec62d712da06d90eecea5fc624d2f5c7c21'
start = donor.index('private def hintWords : Array ℕ')
end = donor.index('private def eFor', start)
lookup = donor[start:end]
old_classifier = 'private def isComp (q : ℕ) : Bool := or (smallComp q) (w47Residual q)\n\n'
assert original.count(old_classifier) == 1
source = original.replace(old_classifier, lookup)

start = donor.index('private lemma not_prime_of_isComp {')
end = donor.index('\nprivate ', start + 20)
soundness = donor[start:end]
start = source.index('private lemma not_prime_of_isComp {')
end = source.index('\nprivate ', start + 20)
source = source[:start] + soundness + source[end:]

start = source.index('private def c0 := check ')
end = source.index('\ntheorem witness :', start)
old_values = source[start:end]
values, count = re.subn(r'^private def (c\d+ := check )', r'def \1', old_values, flags=re.M)
assert count == 2651
source = source[:start] + 'namespace Certificates\n\n' + values + '\nend Certificates\n' + source[end:]
source = source.replace('(cut c2650).certified.proof', '(cut Certificates.c2650).certified.proof')

old_calls = re.findall(r'^private def (c\d+ := check .*)$', original, re.M)
new_calls = re.findall(r'^def (c\d+ := check .*)$', source, re.M)
assert old_calls == new_calls
assert source[source.index('private def packet : Packet'):source.index('private abbrev Passed')] == \
    original[original.index('private def packet : Packet'):original.index('private abbrev Passed')]
assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', source)
data = source.encode()
assert len(data) <= 524288, len(data)
out = root / 'cached383'
out.mkdir(exist_ok=True)
(out / 'Prime383Cached.lean').write_bytes(data)
record = {
    'original_source_blob': blob(original),
    'donor_source_blob': blob(donor),
    'source_blob': blob(source),
    'source_sha256': hashlib.sha256(data).hexdigest(),
    'bytes': len(data),
    'checkpoint_count': count,
    'checkpoint_calls_identical': True,
    'packet_and_state_decoder_identical': True,
    'soundness': 'Copied guardedResidual_sound and original proper-divisor implication',
    'representation': 'Generated data definitions are grouped in Certificates with their original transparency',
    'kernel_verdict': 'pending',
}
(out / 'source.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record), flush=True)
