"""Generate bounded kernel controls for low-bit truncation at actual clipped prime/squarefree stops."""
import hashlib
import json
from math import isqrt


def fixtures():
    settings = [(11092009835083, 22301, 9043968, 65536),
                (30110134441897, 31110, 26214400, 131072),
                (11092009835083, 22301, 62914560, 262144)]
    fixtures = []
    for x, y, offset, width in settings:
        factor = list(range(y + 1))
        for p in range(2, isqrt(y) + 1):
            if factor[p] != p:
                continue
            for j in range(p * p, y + 1, p):
                if factor[j] == j:
                    factor[j] = p
        squarefree = [True] * (y + 1)
        for j in range(2, y + 1):
            d = factor[j]
            squarefree[j] = j % (d * d) != 0 and squarefree[j // d]
        candidates = {}
        for p in range(17, 242):
            if factor[p] != p:
                continue
            numerator = x // p
            low = max(y // p + 1, numerator // (2 * (offset + width) + 1) + 1)
            high = min(y + 1, numerator // (2 * offset + 1) + 1)
            pairs = []
            for j in range(low, high):
                n = (numerator // j + 1) // 2 - offset
                if 0 < n <= width and squarefree[j] and factor[j] > p:
                    pairs.append((j, n))
            if pairs:
                candidates[p] = pairs
        # Keep three prime rows with the most concrete clipped-prefix queries at this endpoint.
        selected = set(sorted(candidates, key=lambda p: (-len(candidates[p]), p))[:3])
        live = (1 << width) - 1
        for p in range(3, max(selected) + 1, 2):
            if factor[p] != p:
                continue
            if p in selected:
                rows = candidates[p]
                checksum = 0
                for j, n in rows:
                    m = (1 << n) - 1
                    old = live % (m + 1)
                    new = live & m
                    assert old == new
                    checksum ^= old
                for i in (0, 1, 17, width // 2, width - 1):
                    assert bool((live >> i) & 1) == all((2 * (offset + i) + 1) % q
                        for q in range(3, p, 2) if factor[q] == q)
                fixtures.append({"x": x, "y": y, "offset": offset, "width": width, "prime": p,
                                 "query_pairs": rows, "mask": live, "expected": checksum})
            period = 1
            length = p
            while length < width + p:
                period |= period << length
                length *= 2
            live &= ~(period >> ((offset + (p + 1) // 2) % p))
    return fixtures


def benchmark_low_bits(worker, formal, results, command, record, save):
    source = worker / "alternative/middle-slices/LowBitChunk.lean"
    lib = formal / "OMAReductions"
    (lib / "W844LowBitChunk.lean").write_bytes(source.read_bytes())
    data = fixtures()
    parts = ["import OMAReductions.W844LowBitChunk\n\n/-! Exact public-sieve inputs for bit truncation controls. -/\n",
             "namespace W844.LowBitFixture\n"]
    summary = []
    for index, row in enumerate(data):
        lengths = [n for _, n in row["query_pairs"]]
        parts.append(f"def mask{index} : Nat := 0x{row['mask']:x}\n"
                     f"def stops{index} : List Nat := {lengths}\n"
                     f"def check{index} : Nat := 0x{row['expected']:x}\n")
        summary.append({k: v for k, v in row.items() if k not in ("mask", "expected")})
        summary[-1]["mask_sha256"] = hashlib.sha256(bytes.fromhex(
            format(row["mask"], f"0{(row['width'] + 7)//8 * 2}x"))).hexdigest()
    parts.append("def checksum (op : Nat → Nat → Nat) (mask : Nat) (stops : List Nat) : Nat :=\n"
                 "  stops.foldl (fun acc n => Nat.xor acc (op mask n)) 0\n\nend W844.LowBitFixture\n")
    fixture = lib / "W844LowBitFixture.lean"
    fixture.write_text("\n".join(parts), encoding="utf-8")
    record("low-bits.inputs.json", {"rows": summary, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
           "fixture_sha256": hashlib.sha256(fixture.read_bytes()).hexdigest(),
           "query_count": sum(len(row["query_pairs"]) for row in data),
           "scope": "Native arithmetic controls for selected actual cutoffs. These do not establish an endpoint count."})
    if command("low-bits-fixture", ["lake", "build", "OMAReductions.W844LowBitFixture"], 300):
        save("low-bits-fixture")
        return False
    results_by_mode = {}
    for mode, op in (("Masked", "W844.LowBitChunk.clip"), ("Remainder", "(fun a b : Nat => a % 2^b)")):
        name = "W844LowBit" + mode
        file = formal / (name + ".lean")
        tests = [f"theorem row{i} : checksum {op} mask{i} stops{i} = check{i} := by decide +kernel" for i in range(len(data))]
        audit = ["#print axioms W844.LowBitChunk.clip_eq", "#print axioms W844.LowBitChunk.evaluate_eq"]
        audit.extend(f"#print axioms {name}.row{i}" for i in range(len(data)))
        file.write_text("import OMAReductions.W844LowBitFixture\n\n/-! Arithmetic checks on actual sieve masks. -/\n\n"
                        f"namespace {name}\nopen W844.LowBitFixture\nset_option maxRecDepth 50000\n" +
                        "\n".join(tests) + f"\nend {name}\n" + "\n".join(audit) + "\n", encoding="utf-8")
        label = "low-bits-" + mode.lower()
        rc = command(label, ["lake", "env", "lean", "-j1", "-M", "5200", "--json", file.name], 360)
        messages = []
        for line in (results / (label+".stdout")).read_text(encoding="utf-8").splitlines():
            try:
                messages.append(json.loads(line))
            except ValueError:
                continue
        reports = [m["data"] for m in messages if m.get("severity") == "information" and "axioms" in m.get("data", "")]
        names = [line.split()[-1] for line in audit]
        import re
        valid = {}
        for theorem in names:
            report = next((item for item in reports if "'" + theorem + "'" in item), "")
            match = re.search(r"depends on axioms:\s*\[([^\]]*)\]", report)
            axioms = {a.strip() for a in match[1].split(",") if a.strip()} if match else set()
            valid[theorem] = ((bool(match) or "does not depend on any axioms" in report)
                              and axioms <= {"propext", "Classical.choice", "Quot.sound"})
        results_by_mode[mode] = rc == 0 and all(valid.values())
        record(label + ".audit.json", {"accepted": results_by_mode[mode], "axioms": reports, "checked": valid})
        save(label)
    return all(results_by_mode.values())
