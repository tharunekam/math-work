"""Reconstruct the exact complete Lean 4.36 web preflight on standard output.

Run python3 prepare_stable.py > finite-bound.lean. The native project-version
check uses the adjacent triple-exclusion/prepare_sources.py modular build.
"""
from hashlib import sha1
import re
import sys
from urllib.request import urlopen


def git_blob(data):
    return sha1(f"blob {len(data)}".encode() + bytes(1) + data).hexdigest()


def get(path, expected):
    with urlopen("https://raw.githubusercontent.com/" + path, timeout=90) as reply:
        content = reply.read()
    if git_blob(content) != expected:
        raise ValueError("Source hash mismatch at " + path)
    return content.decode("utf-8")


def adapt(module):
    # In 4.36 factorization_def uses multiplicity; 4.33.1 directly uses padicValNat.
    old = "(Nat.factorization_def n Nat.prime_two)"
    new = "(show n.factorization 2 = padicValNat 2 n by rw [Nat.factorization_def n Nat.prime_two, Nat.padicValNat_def])"
    body = module[module.index("namespace Binary"):].rstrip()
    if body.count(old) != 1:
        raise ValueError("Unexpected version-bridge count")
    return body.replace(old, new)


work = "tharunekam/math-work/"
finite = work + "1dde5e5031bb2c961720fc9fc067b364c17f071b/lemmas/"
triple = work + "fa30bf681b9a697bab6657b879510d1e38bab384/verification/erdos1052/coprime-cofactors/binary/residual-factors/triple-exclusion/full-stable.lean"
deep = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1"
upstream = "lefttosolve2/open-math-agents/688c48fe95ba7b37479061ef2a411c9549fb66c4/reductions/"
initial = get(triple, "7a1da370fd581ab42e1a2184e8cca2d0f42962cc")
ancestor = get(upstream + deep + ".lean", "d4d484f850bae90c8f1949b38ccec57ce7ac4281")
finite_paths = get(finite + "BinaryLeastPrimeCertificates.lean", "75990c5f66ea5ac5f7301d9a914f264036f07e58")
final = get(finite + "BinaryResidualFiniteBound.lean", "2891863d97973d109bcfe45ecad200de3e94e801")
namespace = "OMA.R_" + deep.replace(".", "_")
fac_one = re.search(r"^theorem fac_one\b[\s\S]*?(?=\n\n)", ancestor, re.M).group()
source = (initial[:initial.index("#print axioms")] + f"\nnamespace {namespace}\n{fac_one}\nend {namespace}\n\n"
          + adapt(finite_paths) + "\n\n" + adapt(final) + "\n\n#print axioms BinaryResidualFiniteBound.prime_gt_4096\n")
encoded = source.encode("utf-8")
if git_blob(encoded) != "d38d812ba080b23b477202e8f13a12bd1c09bd2a":
    raise ValueError("Assembled source hash mismatch")
sys.stdout.buffer.write(encoded)
