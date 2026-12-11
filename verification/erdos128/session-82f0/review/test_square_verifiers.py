"""Bounded positive and corruption checks for the new square constructor."""
from pathlib import Path
from copy import deepcopy
import hashlib
import json
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CHECKERS = HERE / 'rational-squares'
packet_path = Path(sys.argv[1])
raw = packet_path.read_bytes()
assert hashlib.sha256(raw).hexdigest() == '0262938c8abfe746cb455947a5e9435e26ffd5a2a0f40d8e586df22e3af3f9f7'
original = json.loads(raw)
packet = deepcopy(original)
leaf = packet['tree']
while leaf[0] == 'b':
    leaf = leaf[3]
assert leaf[0] == 'r'
# The independently computed minimum entry of this leaf's residual matrix is
# >0.00445. Subtracting (1/1000)*(w1-w2)^2 leaves every entry nonnegative.
leaf[0] = 'q'
leaf[1].append([[[1, -1] + [0]*11, '1/1000']])


def square_target(p):
    leaf = p['tree']
    while leaf[0] == 'b':
        leaf = leaf[3]
    return leaf[1][2][0]


cases = [('legacy_r_packet', original, True), ('mixed_positive_q_packet', packet, True)]
bad = deepcopy(packet)
square_target(bad)[1] = '-1/1000'
cases.append(('negative_square_weight', bad, False))
bad = deepcopy(packet)
square_target(bad)[0].pop()
cases.append(('wrong_normal_length', bad, False))
bad = deepcopy(packet)
square_target(bad)[0][0] = '1'
cases.append(('noninteger_normal_entry', bad, False))
bad = deepcopy(packet)
square_target(bad)[1] = '10'
cases.append(('oversized_square_negative_residual', bad, False))

report = []
with tempfile.TemporaryDirectory(dir=HERE) as temp:
    temp = Path(temp)
    for name, candidate, expected in cases:
        path = temp / (name + '.json')
        data = json.dumps(candidate, separators=(',', ':')).encode()
        path.write_bytes(data)
        if name == 'mixed_positive_q_packet':
            (CHECKERS / 'mixed-positive-q-fixture.json').write_bytes(data)
        commands = {
            'coefficient_vector': [sys.executable, str(CHECKERS / 'verify_rlt_squares.py'),
                                  '--certificate', str(path), '--mask', '24574',
                                  '--heavy', '1,2,3,4,5,6,7,9', '--alpha', '9/25'],
            'symmetric_matrix': [sys.executable, str(CHECKERS / 'independent_square_review.py'), str(path)],
        }
        for checker, command in commands.items():
            result = subprocess.run(command, capture_output=True)
            passed = result.returncode == 0
            assert passed == expected, (name, checker, result.stderr.decode())
            report.append({'case': name, 'checker': checker, 'expected_accept': expected,
                           'exit_code': result.returncode,
                           'stdout_sha256': hashlib.sha256(result.stdout).hexdigest(),
                           'stderr_last_line': result.stderr.decode().splitlines()[-1:]
                           if result.stderr else []})
            if expected:
                (CHECKERS / (name + '-' + checker + '-receipt.json')).write_bytes(result.stdout)

output = {
    'status': 'all_12_bounded_checks_matched_expected_results',
    'positive_constructor': 'q with nonzero positive weight and signed integer normal',
    'legacy_r_semantics_preserved': True,
    'checks': report,
}
(CHECKERS / 'verifier-tests.json').write_text(json.dumps(output, indent=2)+'\n')
print(json.dumps(output, indent=2))
