"""Test signed antecedent deletions against an unchanged original ordinal witness."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess


def sha(data):
    return hashlib.sha256(data).hexdigest()


def reduce_guard(engine, source, raw, guard):
    def verify(literals):
        r = subprocess.run([engine, source, raw, *map(str, literals)], capture_output=True, text=True)
        if r.returncode == 0:
            v = json.loads(r.stdout)
            assert 2 * v["nodes"] == raw.stat().st_size
            return v
        if r.returncode != 2:
            raise RuntimeError((r.returncode, r.stderr))
        return None

    original = verify(guard)
    if original is None:
        raise ValueError("The input guard does not validate this complete original witness")
    minimal = guard.copy()
    trials = []
    for literal in sorted(guard, key=lambda x: (x > 0, abs(x))):
        trial = [x for x in minimal if x != literal]
        ok = verify(trial)
        if ok is not None:
            minimal = trial
        trials.append([literal, ok is not None])
    verified = verify(minimal)
    if verified != original:
        raise ValueError("Removing a literal changed the replayed source structure")
    return dict(original_sha256=sha(source.read_bytes()), tape_sha256=sha(raw.read_bytes()),
                prior_guard=guard, reduced_guard=minimal, original_replay=verified, trials=trials)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    for name in ["engine", "source", "tape", "guard", "out"]:
        p.add_argument(name, type=Path)
    args = p.parse_args()
    result = reduce_guard(args.engine.resolve(), args.source, args.tape, json.loads(args.guard.read_text()))
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(result["reduced_guard"], result["original_replay"]["nodes"], flush=True)
