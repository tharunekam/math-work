#!/usr/bin/env python3
"""Pack one bounded, source-bound SevenHigh subtree with opaque child holes.

This generator is untrusted. The emitted Lean checker computations and
sharpSound applications must pass before any mathematical result is claimed.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def nat(value):
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise ValueError("Expected a nonnegative integer")
    return value


def lean_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


class Bits:
    def __init__(self):
        self.value = 0
        self.count = 0

    def append(self, value, width):
        if not 0 <= value < 1 << width:
            raise ValueError("Field does not fit its bit width")
        self.value |= value << self.count
        self.count += width

    def varint(self, value):
        if value.bit_length() > 168:
            raise ValueError("The Lean varint reader has a 24-byte fuel bound")
        while value >= 128:
            self.append(128 + value % 128, 8)
            value //= 128
        self.append(value, 8)

    def finish(self):
        # A terminal sentinel preserves trailing zero bits and detects exact
        # stream consumption in the independent roundtrip and Lean examples.
        return self.value | (1 << self.count)


def read_var(buf):
    out, shift = 0, 0
    for _ in range(24):
        byte, buf = buf % 256, buf // 256
        out += (byte % 128) << shift
        if byte < 128:
            return out, buf
        shift += 7
    raise ValueError("Varint fuel exhausted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--generator-dir", type=Path,
                        default=Path(__file__).resolve().parents[2] / "generator")
    parser.add_argument("--max-nodes", type=int, default=64)
    options = parser.parse_args()
    if not 1 <= options.max_nodes <= 512:
        parser.error("Pilot node budget must be 1 through 512")
    fixture = json.loads(options.fixture.read_text())
    config = fixture["config"]
    generator_dir = options.generator_dir.resolve()
    if config["mode"] != "high" or config["seed_modulus"] != 2097152:
        raise ValueError("This pilot uses the current High checker with seed modulus 2097152")
    if config["global_three_budget"] != 7 or config["fermat_bases"] != [2, 3, 5]:
        raise ValueError("Fixture does not match the current arithmetic configuration")
    window_multiplier = nat(config["window_multiplier"])
    if window_multiplier not in (4, 16):
        raise ValueError("Only explicit window multipliers 4 and 16 are supported")
    sources = {"driver": generator_dir / "durable_sharp_v1.py",
               "model": generator_dir / "sharp_model_base.py",
               "arith": generator_dir / "SevenArith.snapshot.lean"}
    for key, path in sources.items():
        if sha(path) != config["source"][key]:
            raise ValueError("Fixture source identity does not match " + key)
    sys.path.insert(0, str(generator_dir))
    spec = importlib.util.spec_from_file_location("frozen_packing_model", sources["driver"])
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    model = module.Model("high", sources["arith"].read_text(), config["seed_modulus"], 7)
    root_X, root_N = list(map(nat, fixture["X"])), nat(fixture["N"])
    nodes = {}

    def branch_primes(X, N, U):
        S, Z, O, _ = model.params(X)
        known = {p for p in X if N <= p}
        return [p for p in model.range_candidates(X, O, S, N, U)
                if not model.skip(p, known, S, Z)]

    def validate(tree, X, N, path):
        U, V, children = tree
        U, V = nat(U), nat(V)
        if U < N or V != window_multiplier * U:
            raise ValueError("Cutoff/window differs from the decoder contract")
        primes = [nat(row[0]) for row in children]
        if primes != sorted(set(primes)) or primes != branch_primes(X, N, U):
            raise ValueError("Explicit branches differ from implicit checker candidates")
        nodes[path] = {"tree": tree, "X": X, "N": N}
        if len(nodes) > options.max_nodes:
            raise ValueError("Pilot node budget exceeded")
        for p, child in children:
            validate(child, [p] + X, p + 1, path + (p,))

    validate(fixture["certificate"], root_X, root_N, ())
    if len(nodes) != fixture["record"]["subtree_nodes"]:
        raise ValueError("Fixture subtree count is inconsistent")
    split_path = next((path for path, row in nodes.items() if len(row["tree"][2]) >= 2), None)
    if split_path is None:
        raise ValueError("Pilot must contain a genuine branching node")
    cuts = [split_path + (p,) for p, _ in nodes[split_path]["tree"][2]]

    def prune(tree, path, cut_paths):
        if path in cut_paths:
            return None
        return [tree[0], tree[1], [[p, prune(child, path + (p,), cut_paths)] for p, child in tree[2]]]

    def encode(tree, X, N, stream):
        if tree is None:
            stream.append(1, 1)
            stream.append(0, 1)
            return
        U, V, children = tree
        if U == N and not children:
            stream.append(0, 1)
            return
        stream.append(3, 2)
        stream.varint(U - N)
        for p, child in children:
            encode(child, [p] + X, p + 1, stream)

    def decode(buf, X, N, fuel):
        if fuel == 0:
            return None, buf
        if buf % 2 == 0:
            return [N, window_multiplier * N, []], buf // 2
        rest = buf // 2
        if rest % 2 == 0:
            return None, rest // 2
        delta, rest = read_var(rest // 2)
        U = N + delta
        children = []
        for p in branch_primes(X, N, U):
            child, rest = decode(rest, [p] + X, p + 1, fuel - 1)
            children.append([p, child])
        return [U, window_multiplier * U, children], rest

    output = options.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if (output / "packing.json").exists():
        old = json.loads((output / "packing.json").read_text())
        if old["fixture_sha256"] != sha(options.fixture):
            raise ValueError("Output already belongs to another fixture")
    parts = []
    for i, path in enumerate(cuts):
        row = nodes[path]
        parts.append({"name": "Child" + str(i), "path": path, "X": row["X"], "N": row["N"],
                      "tree": row["tree"], "holes": []})
    parts.append({"name": "Root", "path": (), "X": root_X, "N": root_N,
                  "tree": prune(fixture["certificate"], (), set(cuts)),
                  "holes": [{"X": nodes[path]["X"], "N": nodes[path]["N"], "child": i}
                            for i, path in enumerate(cuts)]})
    def size_height(tree):
        if tree is None:
            return 1, 1
        children = [size_height(child) for _, child in tree[2]]
        return 1 + sum(s for s, _ in children), 1 + max((h for _, h in children), default=0)

    records = []
    sound_sections = []
    for part in parts:
        stream = Bits()
        encode(part["tree"], part["X"], part["N"], stream)
        packed = stream.finish()
        decoded, rest = decode(packed, part["X"], part["N"], 64)
        if decoded != part["tree"] or rest != 1:
            raise ValueError("Packed stream failed its independent exact roundtrip")
        name = "SharpPacked" + part["name"]
        imports = ["SharpPacking"]
        X, N = lean_list(part["X"]), part["N"]
        holes = "[" + ", ".join(f"({lean_list(h['X'])}, {h['N']})" for h in part["holes"]) + "]"
        lines = [*("import " + m for m in imports), "", "/-!",
                 "One source-derived packed subtree from the bounded SevenHigh pilot.",
                 "Its checker proof and opaque-child composition are local to this subtree.",
                 "No complete exponent-seven certificate is asserted by this module.", "-/", "",
                 "set_option autoImplicit false",
                 "set_option maxRecDepth 4096", "set_option maxHeartbeats 4000000", "",
                 "namespace SevenHigh.PackingPilot." + part["name"], "open SevenHigh.Packing", "",
                 f"def packed : Nat := 0x{packed:x}",
                 f"def certificate : SharpCert := (decodePacked {window_multiplier} 64 {X} {N} packed).1", "",
                 f"theorem consumed : (decodePacked {window_multiplier} 64 {X} {N} packed).2 = 1 := by",
                 "  decide +kernel", "",
                 f"theorem checked : sharpCheck {holes} 64 {X} {N} certificate = true := by",
                 "  decide +kernel", ""]
        sound = ["namespace SevenHigh.PackingPilot." + part["name"], "",
                 "theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :",
                 f"    St P {X} [3] {N} → False := by",
                 f"  refine sharpSound C {holes} ?_ 64 {X} {N} certificate checked",
                 "  intro A B hAB" + (" hstate" if part["holes"] else "")]
        if not part["holes"]:
            sound += ["  simp at hAB"]
        else:
            sound += ["  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hAB",
                      "  rcases hAB with " + " | ".join("h" + str(i) for i in range(len(cuts)))]
            for i in range(len(cuts)):
                sound += [f"  · rcases h{i} with ⟨rfl, rfl⟩",
                          f"    exact SevenHigh.PackingPilot.Child{i}.excluded C hstate"]
        namespace = "SevenHigh.PackingPilot." + part["name"]
        lines += ["", "end " + namespace, "", *(f"#print axioms {namespace}.{t}" for t in ("consumed", "checked"))]
        sound += ["", "end " + namespace, "", f"#print axioms {namespace}.excluded"]
        if part["name"] == "Root":
            sound += [f"#print {namespace}.excluded"]
        sound_sections.append("\n".join(sound))
        content = "\n".join(lines) + "\n"
        if len(content.encode()) > 512 * 1024:
            raise ValueError("Generated Lean file exceeds 512 KiB")
        destination = output / (name + ".lean")
        destination.write_text(content)
        node_count, height = size_height(part["tree"])
        records.append({"module": name, "path": list(part["path"]), "X": part["X"], "N": part["N"],
                        "holes": part["holes"], "packed_bits_without_sentinel": stream.count,
                        "node_count_including_holes": node_count, "height": height,
                        "packed_hex": hex(packed), "lean_bytes": len(content.encode()),
                        "source_sha256": sha(destination), "python_roundtrip": True})
    sound_path = output / "SharpPackedSound.lean"
    sound_source = "import SevenHigh\n" + "".join("import " + part["module"] + "\n" for part in records)
    sound_source += "\n/-! Mathematical interpretation of the separately kernel-checked pilot chunks. -/\n"
    sound_source += "set_option autoImplicit false\n\n" + "\n\n".join(sound_sections) + "\n"
    sound_path.write_text(sound_source)
    manifest = {"soundness_module": "SharpPackedSound", "soundness_source_sha256": sha(sound_path),
                "fixture_sha256": sha(options.fixture), "generator_sha256": sha(Path(__file__)),
                "node_count": len(nodes), "window_multiplier": window_multiplier,
                "split_path": list(split_path), "parts": records, "input_config": config,
                "decoder_source_sha256": sha(Path(__file__).parent / "SharpPacking.lean"),
                "lean_verified": False, "e7_target_proved": False,
                "scope": "Exact bounded subtree only; three data-only chunks verify their Boolean checks, and a separate mathematical module composes opaque child exclusions through sharpSound."}
    (output / "packing.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"nodes": len(nodes), "parts": len(parts), "split_path": list(split_path),
                      "total_packed_bits": sum(r["packed_bits_without_sentinel"] for r in records),
                      "lean_verified": False}, indent=2))


if __name__ == "__main__":
    main()
