"""Rebuild the unchanged 4.33.1 arithmetic definitions used by this native check."""
import argparse
from pathlib import Path
import hashlib

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("original", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
raw = args.original.read_bytes()
expected = "82d732ecd5aeb21662f95f356ddbd4768f6779de"
oid = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
if oid != expected:
    raise ValueError(f"expected original Git blob {expected}, received {oid}")
source = raw.decode()
declarations = source[source.index("private def primList"):source.index("inductive Cert")]
args.output.write_text('import Init\n\nlocal notation "ℕ" => Nat\nnamespace MathFleet.W114.ZeroThree\n'
    + declarations + '\nabbrev nodeTest := checkNode\nabbrev successorList := genChildren\n'
    + 'end MathFleet.W114.ZeroThree\n')
