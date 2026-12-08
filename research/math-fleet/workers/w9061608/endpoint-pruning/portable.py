"""Extract the endpoint-only declarations, with one explicit core-only tactic fallback."""
import argparse
from hashlib import sha256
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("candidate", type=Path)
parser.add_argument("check", type=Path)
parser.add_argument("--portable-candidate", type=Path)
args = parser.parse_args()
raw = args.candidate.read_bytes()
if sha256(raw).hexdigest() not in {
    "15f1db5750c2edac2d7b49c91aa77d1f99623473d3719a5eae758d74bb1015d0",
    "5b62ca0fd14bcbe12a5a3d17d6710426d192a1fb7d39da3ed936707e19538cb3",
}:
    raise ValueError("unexpected recursive-pruning candidate")
source = raw.decode()
before = "cases flag : used.testBit t <;> simp_all\n"
if source.count(before) != 1:
    raise ValueError("unexpected scalar fold proof")
source = source.replace(before, before.rstrip() + " <;> omega\n")
if args.portable_candidate:
    packet = source.encode()
    assert len(packet) <= 512 * 1024
    args.portable_candidate.write_bytes(packet)
    print(len(packet), sha256(packet).hexdigest())

def section(start, stop):
    begin = source.index(start)
    return source[begin:source.index(stop, begin)].strip() + "\n\n"

sections = [
    ("def sweep (neighbors", "theorem sweep_hit"),
    ("def sweepDepth ", "theorem sweepDepth_hit"),
    ("def sweepAll ", "theorem sweepAll_hit"),
    ("def removeLast ", "end W402.EndpointMasks"),
    ("private def removeOne ", "end W402.EndpointMasks"),
]
out = "import Init\n\nnamespace W402.EndpointMasks\n\n"
out += "".join(section(start, stop) for start, stop in sections)
out += "end W402.EndpointMasks\n\n#print axioms W402.EndpointMasks.sweepRowsAll_eq\n"
args.check.write_text(out)
