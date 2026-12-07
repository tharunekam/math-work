"""Reuse both kernel-tested sieves in one proof of the registered slope-19 child."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

TARGET = "proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.H1.lean"
EARLY = "e3e4c4b2d08fb2b6fed585004e05f4aabfaa30ad"
LATE = "5b35f7ed887546244f68168ded11eb26a63183ba"
WIDTH = 262144
OPTIONS = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_pinned(path, expected):
    data = path.read_bytes()
    assert git_blob(data) == expected, path
    return data.decode()


def assemble(early, late):
    marker = "namespace W854.SingleRank18\n"
    common, prefix = early.split(marker, 1)
    common = common.replace(common.splitlines()[0], late.splitlines()[0], 1)
    common = re.sub(r"The exact 234 strict prime ranks below prove the registered slope-18 bound\.", "The 231 strict prime ranks below prove the registered slope-19 bound. The first 454 block boundaries use the previously checked slope-18 sieve cutoff.", common, count=1)
    support, early_table = prefix.split(OPTIONS + "def q0", 1)
    old_boundaries = [(int(i), int(end), int(count)) for i,end,count in re.findall(r"^theorem boundary(\d+) : Fc 15430 (\d+) = (\d+) :=", early_table, re.M)]
    assert len(old_boundaries) == 454 and old_boundaries[-1] == (454,119013376,13057513)
    old_points = dict((int(i), pts) for i,pts in re.findall(r"^def q(\d+) : List \(ℕ × ℕ\) := (\[.*\])$", prefix, re.M))
    assert len(old_points) == 454
    rows = [common, marker + support.strip(), "private abbrev FullBlock (i base total : ℕ) := Checked (i * 262144) base [(262144,total)]"]
    base = 0
    for i, end, count in old_boundaries:
        assert i * WIDTH == end and f"(262144,{count})" in old_points[i-1]
        rows += [OPTIONS + f"private noncomputable def sealed{i-1} : PLift (FullBlock {i-1} {base} {count}) := ⟨by decide +kernel⟩",
                 f"theorem boundary{i} : Fc 15430 {end} = {count} := boundary boundary{i-1} sealed{i-1}.down"]
        base = count
    rows.append("end W854.SingleRank18")
    late = late[late.index("namespace W854.LastRank19\n"):]
    late = late.replace(OPTIONS + "def q0", "private abbrev FullBlock (i base total : ℕ) := Checked (119013376 + i * 262144) base [(262144,total)]\n\n" + OPTIONS + "def q0", 1)
    def block(m):
        i,pts,start,base,end,total = m.groups()
        assert int(start) == 119013376 + int(i)*WIDTH and int(end) == int(start) + WIDTH
        assert f"(262144,{total})" in pts
        data = ""
        if pts == f"[(262144,{total})]":
            check = f"FullBlock {i} {base} {total}"
        else:
            data = f"def q{i} : List (ℕ × ℕ) := {pts}\n\n"
            check = f"Checked {start} {base} q{i}"
        return (data + OPTIONS + f"private noncomputable def sealed{i} : PLift ({check}) := ⟨by decide +kernel⟩\n\n"
                + f"theorem boundary{int(i)+1} : Fc 24299 {end} = {total} := boundary boundary{i} sealed{i}.down")
    row = (re.escape(OPTIONS) + r"def q(\d+) : List \(ℕ × ℕ\) := (\[[^\n]*\])\n\n" +
           re.escape(OPTIONS) + r"private noncomputable def sealed\1 : PLift \(Checked (\d+) (\d+) q\1\) := ⟨by decide \+kernel⟩\n\n" +
           r"theorem ok\1 : Checked \3 \4 q\1 := sealed\1.down\n\n" + re.escape(OPTIONS) +
           r"theorem boundary\d+ : Fc 24299 (\d+) = (\d+) := boundary boundary\1 ok\1")
    late, replaced = re.subn(row, block, late)
    assert replaced == 672, replaced
    late, changed = re.subn(r"( := point \d+ \d+ boundary\d+) ok(\d+)", r"\1 sealed\2.down", late)
    assert changed == 211, changed
    rows.append(late.rstrip())
    out = "\n\n".join(rows) + "\n"
    assert len(re.findall(r"^theorem rank\d+ :", out, re.M)) == 231
    assert out.count("private noncomputable def sealed") == 1126
    assert out.count("private noncomputable def early") == 20
    assert "W854.SingleRank18.slope18" not in out
    assert "def H1 : Prop" not in out and "theorem main :" not in out
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("early", type=Path)
    parser.add_argument("late", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--manifest", type=Path)
    args = parser.parse_args()
    source = assemble(read_pinned(args.early, EARLY), read_pinned(args.late, LATE))
    data = source.encode()
    assert len(data) <= 524288, len(data)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(data)
    scope = dict(target=TARGET, inputs=[EARLY,LATE], source_sha256=hashlib.sha256(data).hexdigest(), source_blob=git_blob(data),
                 bytes=len(data), cutoffs=[15430,24299], segments=[454,672], query_counts=[20,211],
                 rank_count=231, largest_argument=590237533, last_rank=30841310, lower_bound=30841311)
    if args.manifest:
        args.manifest.write_text(json.dumps(scope, indent=2) + "\n")
    print(json.dumps(scope))
