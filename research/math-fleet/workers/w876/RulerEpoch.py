"""Reproduce the finite H1 packing described in RulerEpoch.md (Python 3)."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from math import isqrt


SEED_WIDTH = 60
FIRST_MIDDLE = 18
FIRST_TERMINAL = 35
LABELS_PER_MIDDLE = 900
MIDDLE_PRIME = 15_307
TERMINAL_PRIME = 27_511_871


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(n):
    return n >= 3 and n % 2 == 1 and all(n % d for d in range(3, isqrt(n) + 1, 2))


def small_rows():
    used = set()
    rows = []
    for j in range(FIRST_MIDDLE):
        offsets = []
        for x in range(min(1 << j, SEED_WIDTH + 1)):
            differences = [x - z for z in offsets]
            if used.isdisjoint(differences):
                used.update(differences)
                offsets.append(x)
        rows.append(offsets)
    return rows


def middle_row(j):
    s = LABELS_PER_MIDDLE
    block = j - FIRST_MIDDLE
    positions = sorted(2*s*((block*s + x)**2 % MIDDLE_PRIME) + x for x in range(s))
    separated = []
    for z in positions:
        if not separated or z - separated[-1] > SEED_WIDTH:
            separated.append(z)
    width = 1 << j
    start = 0
    best_start, best_size = 0, 0
    for end, z in enumerate(separated):
        while z - separated[start] >= width:
            start += 1
        size = end + 1 - start
        if size > best_size:
            best_start, best_size = start, size
    base = separated[best_start]
    return [z-base for z in separated[best_start:best_start + best_size]]


def verify_prefix(rows):
    diameter = max(row[-1] for row in rows)
    used = bytearray(diameter + 1)
    count, pairs = 0, 0
    for j, row in enumerate(rows):
        start = 1 << j
        require(row == sorted(set(row)) and row[0] == 0 and row[-1] < start, 'bad row')
        for index, z in enumerate(row):
            if index:
                require(start + z - 1 <= ((count + index)*(j + 1))**2, 'prefix count')
            for smaller in row[:index]:
                difference = z - smaller
                require(not used[difference], 'repeated prefix distance')
                used[difference] = 1
        count += len(row)
        pairs += len(row)*(len(row) - 1)//2
        require(2*start - 1 <= (count*(j + 1))**2, 'row end count')
    require(diameter < TERMINAL_PRIME + 1, 'terminal separation')
    return count, pairs, diameter


def ruler(i):
    q = TERMINAL_PRIME
    return 2*q*i + (i*i % q)


def last_label(first, width):
    low, high = first, TERMINAL_PRIME
    base = ruler(first)
    while high - low > 1:
        mid = (low + high)//2
        if ruler(mid) - base < width:
            low = mid
        else:
            high = mid
    return low


def verify_terminal(count, pairs, enumerate_all):
    first = 0
    table = []
    q = TERMINAL_PRIME
    j = FIRST_TERMINAL
    while True:
        width = 1 << j
        last = last_label(first, width)
        increments = last - first
        factor = j + 1
        if increments:
            # Minimum of (count+t)^2 factor^2 - 2qt over the allowed integers.
            central = q//(factor*factor) - count
            candidates = {max(1, min(increments, t)) for t in (central, central+1)}
            for t in candidates:
                bound = width + 2*q*t + q - 2
                require(((count+t)*factor)**2 >= bound, 'convex envelope')
            if enumerate_all:
                base = ruler(first)
                for t in range(1, increments+1):
                    before = width + ruler(first+t) - base - 1
                    require(before <= ((count+t)*factor)**2, 'exact terminal breakpoint')
        size = increments + 1
        count += size
        pairs += size*(size-1)//2
        table.append([j, first, last, size])
        horizon = (count*factor)**2
        if horizon < 2*width - 1:
            require(last == q-1 and width + ruler(last) - ruler(first) <= horizon,
                    'premature horizon')
            return horizon, count, pairs, table
        first = last
        j += 1


def verify_lean():
    """Compile the worker modules and report the full public-theorem axiom audit."""
    directory = Path(__file__).resolve().parent
    lean = os.environ.get("LEAN", "lean")
    pin = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    modules = ("CyclicRotation", "SeparatedGluing", "BlockCounting", "CubicFloor",
               "PhaseWindow", "PhaseLabels", "WindowEnergy", "QuadraticLabels",
               "RowPacking", "EpochCount")

    def execute(args, env):
        p = subprocess.run(args, env=env, cwd=directory, capture_output=True, text=True)
        return dict(argv=args, exit_status=p.returncode, stdout=p.stdout, stderr=p.stderr)

    version = execute([lean, "--version"], os.environ)
    require(version["exit_status"] == 0 and pin in version["stdout"], "unexpected Lean build")
    record = {"worker_commit": os.environ.get("W876_SOURCE_COMMIT"), "version": version,
              "scope": "Finite research modules, including the two gluing prerequisites.",
              "modules": []}
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        flags = [lean, "-j1", "-DwarningAsError=true"]
        for module in modules:
            path = directory / (module + ".lean")
            obj = Path(tmp, module + ".olean")
            build = execute(flags + ["-o", str(obj), path.name], env)
            row = {"module": module, "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                   "compile": build, "ok": build["exit_status"] == 0}
            record["modules"].append(row)
            if not row["ok"]:
                continue
            row["olean_sha256"] = hashlib.sha256(obj.read_bytes()).hexdigest()
            names = []
            namespace = None
            for line in path.read_text().splitlines():
                if line.startswith("namespace "):
                    namespace = line.split()[1]
                elif line.startswith("theorem "):
                    require(namespace is not None, "theorem without a namespace")
                    names.append(namespace + "." + line.split()[1])
            require(names and len(names) == len(set(names)), "empty or duplicate theorem list")
            audit = Path(tmp, "Audit" + module + ".lean")
            commands = "import " + module + "\n" + "".join("#print axioms " + n + "\n" for n in names)
            audit.write_text(commands)
            output = execute(flags + [str(audit)], env)
            axioms = {}
            for line in output["stdout"].splitlines():
                with_axioms = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
                no_axioms = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
                if with_axioms:
                    axioms[with_axioms[1]] = [a.strip() for a in with_axioms[2].split(",") if a.strip()]
                elif no_axioms:
                    axioms[no_axioms[1]] = []
            row.update(audit_source=commands, audit=output, axioms=axioms)
            row["ok"] = output["exit_status"] == 0 and set(axioms) == set(names) and all(
                set(dependencies) <= allowed for dependencies in axioms.values())
    record["ok"] = all(row["ok"] for row in record["modules"])
    record["public_theorems"] = sum(len(row.get("axioms", {})) for row in record["modules"])
    print(json.dumps(record, indent=2))
    if not record["ok"]:
        raise SystemExit(1)


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument('--enumerate', action='store_true',
                        help='also check every exact terminal pre-mark breakpoint')
    parser.add_argument('--lean', action='store_true', help='compile worker Lean modules and print an axiom receipt')
    args = parser.parse_args()
    if args.lean:
        verify_lean()
        return
    require(prime(MIDDLE_PRIME) and prime(TERMINAL_PRIME), 'non-prime parameter')
    require((FIRST_TERMINAL-FIRST_MIDDLE)*LABELS_PER_MIDDLE <= MIDDLE_PRIME,
            'overlapping middle labels modulo the field prime')
    rows = small_rows() + [middle_row(j) for j in range(FIRST_MIDDLE, FIRST_TERMINAL)]
    prefix, prefix_pairs, diameter = verify_prefix(rows)
    horizon, count, pairs, table = verify_terminal(prefix, prefix_pairs, args.enumerate)
    certificate = {'prefix_offsets': rows, 'terminal_rows': table, 'q': TERMINAL_PRIME}
    encoded = json.dumps(certificate, separators=(',', ':'), sort_keys=True).encode('ascii')
    print(json.dumps({'horizon': horizon, 'marks': count, 'within_row_pairs': pairs,
                      'prefix_marks': prefix, 'prefix_pairs': prefix_pairs,
                      'prefix_max_diameter': diameter, 'last_row': table[-1][0],
                      'terminal_rows': table, 'sha256': hashlib.sha256(encoded).hexdigest()},
                     indent=2))


if __name__ == '__main__':
    main()
