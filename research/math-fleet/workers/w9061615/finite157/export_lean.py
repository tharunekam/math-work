"""Render ordinary Lean proofs of the seven certified 157-profiles using W843's weighted-cover lemmas."""
from pathlib import Path
import json
import sys
import zlib
from verify import PRIMES, WIDTH, verify

NAMESPACE = "Fleet687.Exact157.W9061615"


def pairs(items):
    return "[" + ", ".join(f"({a}, {b})" for a, b in items) + "]"


def render(tree, profile, lines):
    name = "blocked_" + "_".join(map(str, profile))
    fixed = pairs(reversed(list(zip(PRIMES, profile))))
    statement = f"theorem {name} : BlockedFromPrimes spec {fixed} :="
    depth = len(profile)
    if "children" in tree:
        prime = PRIMES[depth]
        children = [render(child, [*profile, r], lines) for r, child in enumerate(tree["children"])]
        cases = "(fun r : Fin 0 => Fin.elim0 r)"
        for child in reversed(children):
            cases = f"(Fin.cases {child} {cases})"
        lines.extend([statement, f"  blockedFromPrimes_of_all_residues {fixed} {prime} (by decide)", f"    {cases}", ""])
    else:
        values = tree["sites"]
        suffix = "_".join(map(str, profile))
        weights, caps = f"weights_{suffix}", f"caps_{suffix}"
        bounds = []
        for p in PRIMES[depth:]:
            masses = [0] * p
            for n, w in values:
                masses[n % p] += w
            bounds.append((p, max(masses)))
        lines.extend([f"private def {weights} : Profile := {pairs(values)}", f"private def {caps} : Profile := {pairs(bounds)}",
                      statement, f"  blockedFromPrimes_of_leaf (spec := spec) {fixed} {weights} {caps}",
                      f"    (leafOK_of_bucketOK (spec := spec) {fixed} {weights} {caps} (by decide +kernel))", ""])
    return name


def main():
    dest = Path(sys.argv[1])
    dest.mkdir(exist_ok=True, parents=True)
    (dest / "Spec157.lean").write_text(f"prelude\nimport WeightedCover\n\nnamespace {NAMESPACE}\nopen Fleet687.Weighted\n\ndef spec : Spec := ⟨{PRIMES}, {WIDTH}, 8⟩\n\nend {NAMESPACE}\n")
    for path in sorted((Path(__file__).parent / "certificates").glob("*.json.zlib")):
        verify(path)
        record = json.loads(zlib.decompress(path.read_bytes()))
        lines = ["prelude", "import Spec157", "import Init.Data.Fin.Lemmas", "", f"namespace {NAMESPACE}",
                 "open Fleet687.Weighted", "", "set_option Elab.async false", "set_option maxHeartbeats 0",
                 "set_option maxRecDepth 100000", ""]
        root = render(record["tree"], record["profile"], lines)
        lines.extend([f"end {NAMESPACE}", "", f"#print axioms {NAMESPACE}.{root}", ""])
        module = "Profile_" + "_".join(map(str, record["profile"]))
        (dest / (module + ".lean")).write_text("\n".join(lines))


if __name__ == "__main__":
    main()
