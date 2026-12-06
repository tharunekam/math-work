"""Restore the checked width-20 oracle and emit bounded verification pages."""
import hashlib
import io
import json
import os
from pathlib import PurePosixPath
import subprocess
import zipfile

ARTIFACT = 15983683182
ARCHIVE_SHA256 = "df0c9f95a6e67895cd7bda0d81755b322f7c250efec124a1700cd8024cd25370"
SOURCE = "c3b2a74bd3400e6cfcb654508f7fe3319e3c3959"


def restore_twenty(build, compiler):
    raw = subprocess.check_output(["gh", "api",
        f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{ARTIFACT}/zip"])
    assert len(raw) == 13639447 and hashlib.sha256(raw).hexdigest() == ARCHIVE_SHA256
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        members = {}
        for path in archive.namelist():
            if path.endswith("/"):
                continue
            name = PurePosixPath(path).name
            assert name not in members, name
            members[name] = path
        def read(name):
            return archive.read(members[name])
        receipt = json.loads(read("MaskCapacity20.receipt.json"))
        assert receipt["compiler"] == compiler and receipt["worker"] == SOURCE
        assert receipt["exit_status"] == 0 and receipt["checked_pages"] == 8192
        assert receipt["groups"] == 512 and receipt["table"]["entries"] == 1048576
        exported = receipt["axioms"]
        assert set(exported) == {"FourTermInterval.MaskCapacity.Table20."+n
                                 for n in ("upper", "interval_upper", "checked")}
        assert all(set(axioms) <= {"propext", "Quot.sound", "Classical.choice"} for axioms in exported.values())
        for name, expected in receipt["sources"].items():
            assert PurePosixPath(name).name == name and name.startswith("MaskCapacity20") and name.endswith(".lean")
            source = read(name)
            assert hashlib.sha256(source).hexdigest() == expected
            obj = name[:-5]+".olean"
            for filename, data in ((name, source), (obj, read(obj))):
                dest = build/filename
                if dest.exists():
                    assert dest.read_bytes() == data
                else:
                    dest.write_bytes(data)
        assert (build/"MaskCapacity20Complete.olean").stat().st_size
        data = read("MaskCapacity20.bin")
        assert len(data) == 2097152 and hashlib.sha256(data).hexdigest() == receipt["table"]["certificate_sha256"]
        caps = bytes(x & 15 for x in data[::2])
        assert hashlib.sha256(caps).hexdigest() == "e7d07c87809a9c40c6c9d5042ffb881e4ec54879a2295368f279e5d93c02c1e5"
        return caps


def score_twenty(n, available, cap):
    def charge(parts):
        start = cost = 0
        for length in parts:
            cost += cap[(available >> start) & ((1 << length)-1)]
            start += length
        return cost

    full, rem = divmod(n, 20)
    parts = [20]*full + ([rem] if rem else [])
    return min(charge(parts), charge(reversed(parts)))


def word_pages(words, population, fixed):
    """Check word encodings in original index order and assemble a balanced tree."""
    lines = [f"def rightSize (w : Nat) := decide (count w.testBit 0 45 = {population})"]
    lines.append(f"def shares (w : Nat) := decide (w &&& {fixed} = {fixed})")
    def emit(lo, hi):
        name = f"words{lo}_{hi}"
        if hi-lo <= 64:
            lines.extend([f"def {name} : List Nat := {words[lo:hi]}",
                          f"private theorem v{name} : enc.verify {lo} {name} = true := by decide +kernel",
                          f"private theorem p{name} : {name}.all rightSize = true := by decide +kernel",
                          f"private theorem s{name} : {name}.all shares = true := by decide +kernel"])
        else:
            mid = (lo+hi)//2
            a, b = emit(lo, mid), emit(mid, hi)
            lines.extend([f"def {name} := {a} ++ {b}",
                          f"private theorem v{name} : enc.verify {lo} {name} = true :=",
                          f"  enc.verify_join v{a} (by decide +kernel) v{b}",
                          f"private theorem p{name} : {name}.all rightSize = true := by",
                          f"  simp only [{name}, List.all_append, p{a}, p{b}, Bool.true_and]",
                          f"private theorem s{name} : {name}.all shares = true := by",
                          f"  simp only [{name}, List.all_append, s{a}, s{b}, Bool.true_and]"])
        return name
    root = emit(0, len(words))
    lines.extend([f"def originalWords := {root}",
                  f"theorem verified : enc.verify 0 originalWords = true := v{root}",
                  f"theorem populations : originalWords.all rightSize = true := p{root}",
                  f"theorem shared : originalWords.all shares = true := s{root}"])
    return lines
