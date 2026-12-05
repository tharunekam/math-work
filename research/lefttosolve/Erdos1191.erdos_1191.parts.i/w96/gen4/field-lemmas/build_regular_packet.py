"""Emit kernel-checkable regular graph and partition certificates from an integer witness."""
import argparse
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path


def packed(values, per_block):
    width = max(1, max(values, default=0).bit_length())
    blocks = []
    for start in range(0, len(values), per_block):
        block = values[start:start + per_block]
        word = sum(v << (j * width) for j, v in enumerate(block))
        blocks.append(word)
    # Replay the exact Lean extraction formula before rendering each table.
    for i, value in enumerate(values):
        word = blocks[i // per_block]
        if (word >> (width * (i % per_block))) % (1 << width) != value:
            raise ValueError(f"packing lost table entry {i}")
    return width, blocks


def render_table(name, values, block_size):
    width, blocks = packed(values, block_size)
    data = ",\n  ".join(str(word) for word in blocks)
    return (f"private def {name}Blocks : Array ℕ := #[\n  {data}]\n"
            f"def {name} : ℕ → ℕ := packedGet {name}Blocks {width} {block_size}\n")


def render_checks(name, bound, chunk):
    leaves, declarations = [], []
    for start in range(0, bound, chunk):
        end = min(start + chunk, bound)
        label = f"{name}_{start}_{end}"
        declarations.append(
            f"private theorem {label} : BlockTrue {name} {start} {end} :=\n"
            f"  block_of_all {name} {start} {end - start} (by decide +kernel)\n")
        leaves.append(label)
    while len(leaves) > 1:
        leaves = [f"(join_blocks {leaves[j]} {leaves[j + 1]})" if j + 1 < len(leaves)
                  else leaves[j] for j in range(0, len(leaves), 2)]
    if not leaves:
        proof = "by intro i _ h; omega"
    else:
        proof = leaves[0]
    declarations.append(
        f"private theorem {name}_all : BlockTrue {name} 0 {bound} :=\n  {proof}\n")
    return "\n".join(declarations)


def create(marks, p, g, multiplier, rotation, name, chunk):
    if not name.isascii() or not name.isidentifier() or not name[0].isalpha():
        raise ValueError("expected an ASCII Lean namespace suffix starting with a letter")
    if chunk <= 0 or p < 3 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError("expected a positive chunk size and an odd prime")
    if any(type(x) is not int or x < 0 for x in marks) or marks != sorted(set(marks)):
        raise ValueError("input marks must be strictly increasing natural numbers")
    period = p - 1
    modulus = p * period
    if gcd(multiplier, modulus) != 1:
        raise ValueError("multiplier must be a unit")
    inv = pow(multiplier, -1, modulus)
    rotation %= modulus
    powers = [1]
    for _ in range(period):
        powers.append(powers[-1] * g % p)
    if powers[-1] != 1 or len(set(powers[:-1])) != period:
        raise ValueError("generator fails the supplied affine graph")
    roots = [p] * p
    for z in range((p + 1) // 2):
        roots[z * z % p] = z
    for z in range(p):
        r = roots[z * z % p]
        if r >= p or r * r % p != z * z % p:
            raise ValueError(f"incorrect square root at residue {z}")
    regular, exceptional, owners = [], [], []
    lift = [0] * p
    off_graph = extra_lifts = 0
    for i, x in enumerate(marks):
        d = (x + rotation) * inv
        key = d % p
        if key == powers[d % period] and lift[key] == 0:
            lift[key] = x + 1
            owners.append((True, len(regular)))
            regular.append(i)
        else:
            if key == powers[d % period]:
                extra_lifts += 1
            else:
                off_graph += 1
            owners.append((False, len(exceptional)))
            exceptional.append(i)
    r, e, n = len(regular), len(exceptional), len(marks)
    owners = [j if reg else r + j for reg, j in owners]
    for i, owner in enumerate(owners):
        recovered = regular[owner] if owner < r else exceptional[owner - r]
        if recovered != i:
            raise ValueError(f"wrong owner for mark {i}")
    for i in regular:
        d = (marks[i] + rotation) * inv
        if lift[d % p] != marks[i] + 1 or powers[d % period] != d % p:
            raise ValueError(f"wrong lift for mark {i}")
    declarations = [
        "import W96FieldLookup\n",
        f"/-! Checked affine field graph and membership tables for the {name} witness. -/\n",
        f"namespace W96{name}Regular\n\nopen W96AffineFieldGraph W96FieldLookup\n"
        "set_option maxRecDepth 3000\nset_option maxHeartbeats 4000000\n",
        f"private instance : Fact (Nat.Prime {p}) := ⟨by norm_num⟩\n",
    ]
    for label, values in (("inputAt", marks), ("powerAt", powers), ("liftAt", lift), ("rootAt", roots),
                          ("regularIndex", regular), ("exceptionIndex", exceptional), ("ownerAt", owners)):
        declarations.append(render_table(label, values, chunk))
    declarations.extend((
        "def regularAt (i : ℕ) : ℕ := inputAt (regularIndex i)\n"
        "def exceptionalAt (i : ℕ) : ℕ := inputAt (exceptionIndex i)\n",
        f"def marks : List ℕ := (List.range {n}).map inputAt\n"
        f"def regular : List ℕ := (List.range {r}).map regularAt\n"
        f"def exceptional : List ℕ := (List.range {e}).map exceptionalAt\n",
        f"private def cycleStep : ℕ → Bool := stepOK {p} {g} powerAt\n"
        f"private def regularRow : ℕ → Bool := rowOK {p} {period} {inv} {rotation} powerAt liftAt regularAt\n"
        f"private def originRow : ℕ → Bool := ownerOK {r} {e} inputAt regularAt exceptionalAt ownerAt\n",
        f"private def rootRow : ℕ → Bool := rootOK {p} rootAt\n",
        render_checks("cycleStep", period, chunk),
        render_checks("rootRow", p, chunk),
        render_checks("regularRow", r, chunk),
        render_checks("originRow", n, chunk),
        f"theorem regular_sidon : IsSidon {{x : ℕ | x ∈ regular}} :=\n"
        f"  sidon_checked_rows (p := {p}) (period := {period}) (inv := {inv}) (shift := {rotation})\n"
        f"    (count := {r}) {g} powerAt liftAt regularAt (by decide) (by decide +kernel)\n"
        "    (by decide +kernel) cycleStep_all regularRow_all\n",
        "theorem marks_covered {x : ℕ} (hx : x ∈ marks) : x ∈ regular ∨ x ∈ exceptional :=\n"
        "  cover_of_owner inputAt regularAt exceptionalAt ownerAt originRow_all hx\n",
        f"def rejects : ℕ → Bool := excludes {p} {period} {inv} {rotation} {(p + 1) // 2} powerAt rootAt liftAt\n",
        "theorem rejects_regular {t : ℕ} (ht : rejects t = true) :\n"
        "    ∀ x ∈ regular, ∀ y ∈ regular, t ≠ x + y := by\n"
        "  obtain ⟨periodOne, powerSpec, graph, lookup⟩ :=\n"
        f"    decoders_checked_rows (p := {p}) (period := {period}) (inv := {inv}) (shift := {rotation})\n"
        f"      (count := {r}) {g} powerAt liftAt regularAt (by decide) (by decide +kernel)\n"
        "      (by decide +kernel) cycleStep_all regularRow_all\n"
        f"  exact excludes_sound {g} {(p + 1) // 2} (by decide +kernel) periodOne powerAt rootAt liftAt powerSpec\n"
        "    (roots_of_blocks rootAt rootRow_all) {x : ℕ | x ∈ regular} graph lookup ht\n",
        f"end W96{name}Regular\n"))
    receipt = dict(prime=p, generator=g, multiplier=multiplier, inverse=inv, rotation=rotation,
                   period=period, input_marks=n, regular_marks=r, exceptional_marks=e,
                   off_graph=off_graph, extra_lifts=extra_lifts,
                   regular_unordered_pairs=r*(r+1)//2, residual_unordered_pairs=r*e+e*(e+1)//2)
    return "\n".join(declarations), receipt


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("name")
    cli.add_argument("witness", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--parameters", nargs=4, type=int, required=True,
                     metavar=("PRIME", "GENERATOR", "MULTIPLIER", "ROTATION"))
    cli.add_argument("--chunk", type=int, default=128)
    args = cli.parse_args()
    raw = args.witness.read_bytes()
    text, receipt = create(json.loads(raw)["marks"], *args.parameters, args.name, args.chunk)
    source = text.encode()
    args.output.write_bytes(source)
    receipt.update(witness_sha256=sha256(raw).hexdigest(), lean_sha256=sha256(source).hexdigest(),
                   lean_bytes=len(source), generator_sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(receipt, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
