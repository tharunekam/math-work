"""Run and independently verify the selected AP branches of one existing W117 guard."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    here = Path(__file__).resolve().parent
    formula, solver, guard_roster, output = map(Path, sys.argv[1:5])
    case_id = int(sys.argv[5])
    output.mkdir(parents=True, exist_ok=True)
    request = json.loads((here / "request.json").read_text())
    expected = request["targets"][str(case_id)]
    original = formula.read_bytes()
    raw_roster = guard_roster.read_bytes()
    assert digest(original) == request["formula_sha256"]
    assert digest(raw_roster) == request["roster_sha256"]
    assert json.loads(raw_roster)[case_id] == expected["canonical_guard"]
    rows = [list(map(int, line.split()))[:-1] for line in original.splitlines()
            if line[:1].isdigit() or line.startswith(b"-")]
    options = expected["one_based_options"]
    assert len(options) == len(set(options))
    assert set(options) <= set(rows[expected["positive_original_row"]-1])
    trail = set(expected["canonical_guard"]) | {-x for x in options}
    hints = expected["all_blue_original_rup"]
    for index, hint in enumerate(hints):
        clause = rows[hint-1]
        assert not any(x in trail for x in clause)
        free = [x for x in clause if -x not in trail]
        if index + 1 == len(hints):
            assert not free
        else:
            assert len(free) == 1
            trail.update(free)
    results = []
    for target in expected["targets"]:
        x = target["option"]
        i = options.index(x)
        guard = expected["canonical_guard"] + [-v for v in options[:i]] + [x]
        assert guard == target["guard"]
        if x not in expected["compute_options"]:
            continue
        raw = (output / f"{case_id}-{x}.u16").resolve()
        if raw.exists():
            raise RuntimeError(f"unexpected previous output {raw}")
        cmd = [str(solver.resolve()), str(formula.resolve()), str(raw),
               str(request["word_limit"]), *map(str, guard)]
        start = time.monotonic()
        try:
            p = subprocess.run(cmd, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT,
                               timeout=request["seconds_per_option"])
            rc, log = p.returncode, p.stdout
        except subprocess.TimeoutExpired as err:
            rc = 124
            log = (err.stdout or b"").decode(errors="replace") if isinstance(err.stdout, bytes) else err.stdout or ""
        item = dict(red=x, guard=guard, exit=rc, seconds=round(time.monotonic()-start, 3))
        (output / f"{case_id}-{x}.log").write_text(log)
        if rc == 20:
            proof = raw.read_bytes()
            if len(proof) % 2 or not proof:
                raise ValueError("invalid AP proof length")
            check = subprocess.run(["node", str(here / "verify.cjs"), str(formula),
                                    json.dumps(guard), str(raw)], text=True,
                                   capture_output=True, check=True)
            replay = json.loads(check.stdout.strip())
            assert replay["nodes"] * 2 == len(proof)
            archive = raw.with_suffix(".u16.gz")
            archive.write_bytes(gzip.compress(proof, compresslevel=6, mtime=0))
            item.update(replay=replay, sha256=digest(proof), archive=archive.name,
                        archive_sha256=digest(archive.read_bytes()))
        elif rc == 10:
            raise RuntimeError(f"producer reported a satisfying model: {log}")
        elif rc not in (0, 124):
            raise RuntimeError(f"unexpected exit {rc}: {log}")
        raw.unlink(missing_ok=True)
        results.append(item)
        (output / "receipts.json").write_text(json.dumps(results, indent=2)+"\n")
        print(json.dumps(item), flush=True)

if __name__ == "__main__":
    main()
