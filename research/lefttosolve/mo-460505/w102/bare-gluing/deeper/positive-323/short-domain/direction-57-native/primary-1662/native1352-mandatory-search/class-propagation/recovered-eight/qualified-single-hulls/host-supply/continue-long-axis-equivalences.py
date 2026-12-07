"""Resume the 6,695 immutable hypotheses on 34 original native supports."""
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

def ordered_prefix(data, keys):
    result = []
    for line, key in zip(data.splitlines(keepends=True), keys):
        fields = line.split()
        if not line.endswith(b"\n") or len(fields) < 4 or fields[0] != str(key).encode():
            break
        if fields[3] not in (b"E", b"C", b"U"):
            break
        result.append(line)
    return result

def replace(path, data):
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_bytes(data)
    os.replace(tmp, path)

def proceed(base, number, keys):
    supply = base / "host-supply"
    dest = supply / "global-long"
    stem = f"mark-{number:02}"
    file = lambda ext: dest / (stem + ext)
    roots, result, proof = file(".txt"), file(".tsv"), file(".verified.json")
    assert [int(k) for k in roots.read_text().splitlines()] == keys
    if proof.exists():
        r = json.loads(proof.read_bytes())
        assert r["requested"] == len(keys)
        assert r["requested_sha256"] == hashlib.sha256(roots.read_bytes()).hexdigest()
        return
    interim, pending, suffix = file(".partial"), file(".new"), file(".resume-roots")
    if not result.exists():
        prior = ordered_prefix(interim.read_bytes(), keys) if interim.exists() else []
        if pending.exists() and suffix.exists():
            old = [int(k) for k in suffix.read_text().splitlines()]
            start = len(keys) - len(old)
            assert 0 <= start <= len(prior) and keys[start:] == old
            extra = ordered_prefix(pending.read_bytes(), old)
            overlap = min(len(extra), len(prior)-start)
            assert prior[start:start+overlap] == extra[:overlap]
            if start + len(extra) > len(prior):
                prior = prior[:start] + extra
        replace(interim, b"".join(prior))
        # The dedicated pending filename is cleared only after its flushed prefix has
        # been folded into the atomic per-mark checkpoint.
        if pending.exists():
            pending.unlink()
        replace(suffix, "".join(f"{k}\n" for k in keys[len(prior):]).encode())
        if len(prior) < len(keys):
            cmd = [supply / "global-sparse", base / "physical-1352-saturated.u8",
                   base / "classes-1352.u32", base / "known.tsv", supply / "global-short/input.bin",
                   suffix, pending]
            run = subprocess.run(cmd)
            if pending.exists():
                prior += ordered_prefix(pending.read_bytes(), keys[len(prior):])
                replace(interim, b"".join(prior))
            if run.returncode:
                raise RuntimeError((stem, "retained cases", len(prior), run.returncode))
        assert len(prior) == len(keys)
        os.replace(interim, result)
    assert [int(l.split()[0]) for l in result.read_bytes().splitlines()] == keys
    subprocess.run([sys.executable, supply / "replay-global-equivalences.py", base, roots,
                    result, supply / "global-short/input.bin"], check=True)
    print(number, len(keys), json.loads(proof.read_bytes())["statistics"], flush=True)

if __name__ == "__main__":
    base = Path(sys.argv[1]).resolve()
    groups = json.loads((base / "host-supply/global-long/all-hole-roots.json").read_bytes())
    assert len(groups) == 34 and "7" not in groups and "19" not in groups
    assert sum(map(len,groups.values())) == len(set().union(*groups.values())) == 6695
    for mark, keys in sorted(groups.items(), key=lambda row:(len(row[1]), int(row[0]))):
        proceed(base, int(mark), keys)
