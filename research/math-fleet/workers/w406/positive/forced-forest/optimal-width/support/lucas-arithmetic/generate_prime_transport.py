"""Use the checked arithmetic modules to derive all retained prime certificates."""

import hashlib
import json
from pathlib import Path
import sys


data_path, root = [Path(value).resolve() for value in sys.argv[1:]]
data = json.loads(data_path.read_bytes())
rows = data["certificates"]
targets = data["targets"]
assert len(rows) == 1046 and len(targets) == 395
seen = {2}


def conjunction(names):
    return "".join("⟨" + name + ", " for name in names) + "True.intro" + "⟩" * len(names)


lines = [
    "module",
    "public import MathFleet.W406.LucasArithmetic.All",
    "public import MathFleet.W406.LucasArithmetic.PrimalityAPI",
    "@[expose] public section",
    "",
    "/- Each primality implication uses an independently kernel-checked Lucas row.",
    "The certificate recurrence and base-256 arithmetic retain the W114 credit. -/",
    "namespace MathFleet.W406.RetainedPrimeCertificates",
    "open MathFleet.W406.PrimeCertificates MathFleet.W406.LucasScalars",
    "set_option maxRecDepth 65536",
    "set_option maxHeartbeats 15000000",
    "",
    "private theorem p2 : Nat.Prime 2 := Nat.prime_two",
    "",
]
for position, (n, witness, factors) in enumerate(rows[1:]):
    assert all(factor in seen for factor in factors)
    batch, offset = divmod(position, 16)
    membership = "List.mem_cons.mpr (Or.inl rfl)"
    for _ in range(offset):
        membership = "List.mem_cons.mpr (Or.inr (" + membership + "))"
    lines.extend([
        f"private theorem p{n} : Nat.Prime {n} :=",
        f"  certify_of_checks {n} {witness} [{','.join(map(str, factors))}]",
        "    " + conjunction([f"p{factor}" for factor in factors]),
        f"    (List.all_eq_true.mp good{batch} _ ({membership}))",
        "",
    ])
    seen.add(n)
assert all(value in seen for value in targets)
lines.extend([
    "def retained : List Nat := [" + ",".join(map(str, targets)) + "]",
    "",
    "theorem all_prime : PrimeList retained :=",
    "  " + conjunction([f"p{n}" for n in targets]),
    "",
    "theorem prime_of_mem {q : Nat} (hq : q ∈ retained) : Nat.Prime q := by",
    "  have member : ∀ xs : List Nat, PrimeList xs → ∀ p ∈ xs, Nat.Prime p := by",
    "    intro xs",
    "    induction xs with",
    "    | nil => simp",
    "    | cons h t ih =>",
    "      intro ok p hp",
    "      rcases List.mem_cons.mp hp with eq | rest",
    "      · subst p",
    "        exact ok.1",
    "      · exact ih ok.2 p rest",
    "  exact member retained all_prime q hq",
    "",
    "#print axioms prime_of_mem",
    "end MathFleet.W406.RetainedPrimeCertificates",
    "",
])
source = "\n".join(lines).encode()
path = root / "MathFleet/W406/LucasArithmetic/Primality.lean"
path.write_bytes(source)
manifest = {
    "checked_entries": len(rows), "targets": len(targets),
    "source_sha256": hashlib.sha256(data_path.read_bytes()).hexdigest(),
    "formal_conjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    "modules": [{
        "module": "MathFleet.W406.LucasArithmetic.Primality",
        "path": path.relative_to(root).as_posix(),
        "sha256": hashlib.sha256(source).hexdigest(), "bytes": len(source),
        "imports": ["MathFleet.W406.LucasArithmetic.All", "MathFleet.W406.LucasArithmetic.PrimalityAPI"],
        "theorem": "MathFleet.W406.RetainedPrimeCertificates.prime_of_mem",
    }],
}
(root / "primality-final.json").write_text(json.dumps(manifest, indent=2) + "\n")
pilot = source.decode().split("private theorem p" + str(rows[17][0]) + " :", 1)[0]
pilot = pilot.replace("public import MathFleet.W406.LucasArithmetic.All",
                      "public import MathFleet.W406.LucasArithmetic.Batch000")
pilot = pilot.replace("namespace MathFleet.W406.RetainedPrimeCertificates",
                      "namespace MathFleet.W406.PrimeTransportPilot")
pilot += ("theorem checked_prime : Nat.Prime " + str(rows[16][0]) + " := p" + str(rows[16][0])
          + "\n\n#print axioms checked_prime\nend MathFleet.W406.PrimeTransportPilot\n")
pilot_path = path.with_name("TransportPilot.lean")
pilot_path.write_text(pilot)
pilot_manifest = {
    "checked_entries": 17, "targets": 1,
    "modules": [{
        "module": "MathFleet.W406.LucasArithmetic.TransportPilot",
        "path": pilot_path.relative_to(root).as_posix(),
        "sha256": hashlib.sha256(pilot.encode()).hexdigest(), "bytes": len(pilot.encode()),
        "imports": ["MathFleet.W406.LucasArithmetic.Batch000", "MathFleet.W406.LucasArithmetic.PrimalityAPI"],
        "theorem": "MathFleet.W406.PrimeTransportPilot.checked_prime",
    }],
}
(root / "primality-pilot.json").write_text(json.dumps(pilot_manifest, indent=2) + "\n")
print(len(source), manifest["modules"][0]["sha256"])
