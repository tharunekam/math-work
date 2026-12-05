"""Prove both three-digit prefix maxima with small reusable maxima and constant-quotient intervals."""
import argparse
import hashlib
import json
import math
import os
import shutil
import subprocess
import time
from collections import defaultdict
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--output", required=True, type=Path)
parser.add_argument("--lean", default="lean")
args = parser.parse_args()
out = args.output.resolve()
out.mkdir(exist_ok=True, parents=True)
source_dir = Path(__file__).resolve().parent
for name in ("HeadCore", "HeadSegments"):
    source = source_dir / (name + ".lean")
    if not source.exists():
        candidates = [source_dir.parent / folder / (name+".lean") for folder in ("sharp-heads", "sharp-check")]
        source = next(path for path in candidates if path.exists())
    target = out / source.name
    if source.resolve() != target.resolve():
        shutil.copyfile(source, target)

weights = [1] + [math.prod(map(int, str(x))) for x in range(1, 1000)]
def bound_intervals(a, b, count, ceiling):
    total = sum(max(weights[a // q:b // q + 1]) for q in range(1, count + 1))
    if total <= ceiling:
        return [(a, b)]
    middle = (a + b) // 2
    return bound_intervals(a, middle, count, ceiling) + bound_intervals(middle + 1, b, count, ceiling)

def quotient_blocks(a, b, count):
    start = 1
    while start <= count:
        lower, upper = a // start, b // start
        stop = min(count, a // lower if lower else count, b // upper if upper else count)
        yield start, stop, lower, upper
        start = stop + 1

bounds = {count: bound_intervals(0, 999, count, ceiling) for count, ceiling in [(99,2076),(999,4007)]}
required = defaultdict(set)
cases = []
for count, rows in bounds.items():
    for first, last in [*rows, (999,999)]:
        blocks = list(quotient_blocks(first, last, count))
        cases.append((count, first, last, blocks))
        for _, _, a, b in blocks:
            required[a].add(b-a)

namespace = "A093811.ThreeDigitEnvelope"
def module(name, imports, statements):
    lines = ["prelude", *["import " + dep for dep in imports], "", "namespace " + namespace, ""]
    lines.extend(statements)
    lines.extend(["", "end " + namespace, ""])
    (out / (name + ".lean")).write_text("\n".join(lines))

# Partition declarations into modest modules, reusing the previous exact maximum in every step.
cap_modules, cap_for, statements, module_id = [], {}, [], 0
def flush():
    global statements, module_id
    name = "HCap" + str(module_id)
    module(name, ["HeadSegments"], statements)
    cap_modules.append(name)
    statements = []
    module_id += 1

for first, wanted in sorted(required.items()):
    if len(statements) > 900:
        flush()
    cap_for[first] = "HCap" + str(module_id)
    old, value = None, 0
    for width in range(max(wanted)+1):
        value = max(value, weights[first+width])
        name = "cap" + str(first) + "w" + str(width)
        scope = "" if width in wanted else "private "
        statements.append(f"{scope}theorem {name} : localCap {first} {width}={value} := by")
        if width == 0:
            statements.append("  rfl")
        else:
            statements += [f"  change max (localCap {first} {width-1}) (digitP 3 {first+width}) = {value}",
                           f"  rw [{old}] <;> rfl"]
        old = name
if statements:
    flush()

interval_modules = []
for count, first, last, blocks in cases:
    name = f"HInterval{count}x{first}"
    interval_modules.append(name)
    statements = [f"private theorem step0 : intervalSum {first} {last} 0=0 := rfl"]
    total = 0
    for start, stop, low, high in blocks:
        n = stop-start+1
        value = max(weights[low:high+1])
        total += n*value
        statements += [f"private theorem step{stop} : intervalSum {first} {last} {stop}={total} := by",
                       "  calc",
                       f"    _ = intervalSum {first} {last} {start-1}+{n}*{value} := quotient_segment "
                       f"{first} {last} {start-1} {n} {low} {high} {value} (by decide) (by decide) (by decide) (by decide) cap{low}w{high-low}",
                       f"    _ = _ := by rw [step{start-1}]"]
    statements += [f"theorem checked{name} : intervalSum {first} {last} {count}={total} := step{count}"]
    imports = ["HeadSegments", *sorted({cap_for[low] for _, _, low, _ in blocks})]
    module(name, imports, statements)

statements = []
for count, ceiling in [(99,2076),(999,4007)]:
    statements += [f"theorem bound{count} {{y : Nat}} (hy : y<1000) : sumAt y {count}≤{ceiling} := by"]
    for i,(first,last) in enumerate(bounds[count]):
        prefix = "  "
        if i+1 < len(bounds[count]):
            statements.append(f"  by_cases h{first} : y≤{last}")
            prefix = "  · "
        statements.append(prefix+f"have e := intervalSum_sound (lo:={first}) (hi:={last}) (y:=y) (by omega) (by omega) {count}")
        indent = "    " if prefix.endswith("· ") else "  "
        statements.extend([indent+f"rw [checkedHInterval{count}x{first}] at e", indent+"omega"])
statements.extend(["theorem sharp_maxima : (∀ y, y<1000 → sumAt y 99≤2076 ∧ sumAt y 999≤4007) ∧",
                   "    sumAt 999 99=2076 ∧ sumAt 999 999=4007 :=",
                   "  ⟨fun _ h => ⟨bound99 h,bound999 h⟩,",
                   "    (point_segment 999 99).trans checkedHInterval99x999,",
                   "    (point_segment 999 999).trans checkedHInterval999x999⟩",
                   "#print axioms sharp_maxima"])
module("SharpHeads", interval_modules, statements)

env = dict(os.environ)
env["LEAN_PATH"] = str(out) + (":" + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
record_file = out / "kernel-receipt.json"
record = {}
for name in ["HeadCore","HeadSegments",*cap_modules,*interval_modules,"SharpHeads"]:
    source = out / (name+".lean")
    command = [args.lean,"-j1","-DwarningAsError=true","-o",name+".olean",source.name]
    start = time.monotonic()
    result = subprocess.run(command, cwd=out, env=env, capture_output=True, text=True)
    log = result.stdout+result.stderr
    record[name] = {"exit":result.returncode,"elapsed_seconds":round(time.monotonic()-start,2),
                    "source_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),"diagnostics":log}
    record_file.write_text(json.dumps(record,indent=2)+"\n")
    print(name, result.returncode, record[name]["elapsed_seconds"], log.strip(), flush=True)
    if result.returncode != 0 or "sorryAx" in log:
        raise SystemExit(result.returncode or 1)
assert "sharp_maxima" in record["SharpHeads"]["diagnostics"]
