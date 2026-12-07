"""Reconstruct all affine inclusions between normalized 450-site profiles of the 36th primorial."""
import argparse
import itertools
import json
from pathlib import Path


def catalogue(cutoff, width, fixed_primes):
    primes = [p for p in range(2, cutoff + 1) if all(p % q for q in range(2, p))]
    profiles = list(itertools.product([0], *(range(p) for p in fixed_primes[1:])))
    labels = ["-".join(map(str, rs[1:])) for rs in profiles]
    indices = {rs: i for i, rs in enumerate(profiles)}
    live = [[n for n in range(1, width + 1) if all(n % p != r for p, r in zip(fixed_primes, rs))]
            for rs in profiles]
    maps = [{} for _ in profiles]
    raw_count = 0
    for i, positions in enumerate(live):
        for sign in (1, -1):
            lower = 1 - min(sign * n for n in positions)
            upper = width - max(sign * n for n in positions)
            for shift in range(lower, upper + 1):
                image = [sign * n + shift for n in positions]
                options = []
                for j, p in enumerate(fixed_primes):
                    residues = set(range(p)) if j else {0}
                    options.append(sorted(residues.difference(n % p for n in image)))
                for target in itertools.product(*options):
                    j = indices[target]
                    raw_count += 1
                    maps[i].setdefault(j, (sign, shift))

    classes = []
    groups = {}
    for i, targets in enumerate(maps):
        if i in groups:
            continue
        members = sorted((j for j in targets if i in maps[j]), key=labels.__getitem__)
        group = len(classes)
        classes.append(members)
        groups.update((j, group) for j in members)
    minima = set(range(len(classes)))
    for i, targets in enumerate(maps):
        for j in targets:
            if groups[i] != groups[j]:
                minima.discard(groups[j])
            if not maps[j].keys() <= targets.keys():
                raise ValueError("inclusions are not closed under composition")
    minima = sorted(minima)
    reps = [classes[g][0] for g in minima]
    moves = []
    identities = 0
    for j, target in enumerate(profiles):
        if j in reps:
            continue
        i = next(i for i in reps if j in maps[i])
        source = profiles[i]
        sign, shift = maps[i][j]
        for p, old, new in zip(fixed_primes, source, target):
            if sign * (new - shift) % p != old:
                raise ValueError("incorrect pullback of a fixed prime")
        checks = 0
        for n in live[i]:
            moved = sign * n + shift
            if moved not in live[j]:
                raise ValueError("incorrect image")
            for p in primes:
                if sign * (moved % p - shift) % p != n % p:
                    raise ValueError("incorrect pullback of a possible covering residue")
                checks += 1
        identities += checks
        moves.append({"source": labels[i], "target": labels[j], "sign": sign, "shift": shift, "checks": checks})
    return {
        "cutoff": cutoff, "width": width, "fixed_primes": fixed_primes, "profiles": len(profiles),
        "all_affine_maps": raw_count, "distinct_directed_edges": sum(map(len, maps)),
        "equivalence_classes": len(classes), "minimal_classes": [[labels[i] for i in classes[g]] for g in minima],
        "representatives": [labels[i] for i in reps], "transports": moves, "identities": identities,
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path)
    ap.add_argument("--verify", action="store_true")
    args = ap.parse_args()
    for name, fixed, total in [("seven", [2,3,5,7], 21), ("eleven", [2,3,5,7,11], 189)]:
        path = args.directory / ("plan-" + name + ".json")
        plan = catalogue(151, 450, fixed)
        if len(plan["representatives"]) != total:
            raise ValueError("unexpected source count")
        if args.verify:
            if json.loads(path.read_bytes()) != plan:
                raise ValueError("derived plan differs: " + name)
        else:
            path.write_text(json.dumps(plan, indent=2) + "\n")
        print(name, total, plan["profiles"], plan["identities"], flush=True)


if __name__ == "__main__":
    main()
