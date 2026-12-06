"""Certify exact right-side maxima for all twelve extremal 23-site tails."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "boundary"))
from masked_partition_project import prepare
from dense_scores import emit_scores

build, prior, executable = (Path(a).resolve() for a in sys.argv[1:4])
space = "Erdos142Interval90.SharpTail14"
stock, version, caps, _, _ = prepare(build, prior, executable, "SharpTail14", space)
data = json.loads((HERE.parent / "boundary/matrix/extremal14-supports.json").read_bytes())["supports"]
assert len(data) == 12 and [r["tail"] for r in data] == sorted({r["tail"] for r in data})
original = json.loads((HERE.parent / "checker/maximal-tail-full-fibres.json").read_bytes())
assert original["run"] == "47668178826" and original["job"] == 146140875160 and original["exit_status"] == 0
archive = original["original_artifact"]
assert archive["id"] == 16004875710 and archive["digest"] == "sha256:0618beea7fb577321d9df5da2f453461fd056501f3b7b660623aff3c8ecf93a2"
raw = subprocess.check_output(["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{archive['id']}/zip"])
assert "sha256:" + sha256(raw).hexdigest() == archive["digest"]
with ZipFile(BytesIO(raw)) as z:
    matches = [n for n in z.namelist() if PurePosixPath(n).name == "Tail14Classified.lean"]
    assert len(matches) == 1
    (build / "Tail14Classified.lean").write_bytes(z.read(matches[0]))
stock.kernel(build, "Tail14Classified")
assert original["tails"] == [row["tail"] for row in data]

def emit(name, imports, lines):
    header = ["import "+d for d in imports] + ["", "namespace "+space,
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.DensePopulation",
        "set_option maxHeartbeats 0", "set_option maxRecDepth 131072", ""]
    (build / (name+".lean")).write_text("\n".join(header+lines+["end "+space,""]),
                                        encoding="utf-8", newline="\n")
    stock.kernel(build, name)

scores = "SharpTail14Scores"
emit_scores(scores, caps, emit, "SharpTail14")
third = [[(sum(1 << (p-i*d) for i in range(3)), 1 << (p+d))
          for d in range(1, min(p//2, 89-p)+1)] for p in range(90)]

def advance(word, point, bans):
    for requirements, last in third[point]:
        if word & requirements == requirements:
            bans |= last
    return bans

def verify(row):
    t, limit = row["tail"], row["right_max"]
    anchor = t << 22
    assert anchor == row["support"] and t.bit_count() == 14 and limit in (17, 18)
    right = row["witness"][0] + (row["witness"][1] << 22)
    board = anchor + (right << 45)
    assert right < 2**45 and right.bit_count() == limit
    assert all(not (board & (board>>d) & (board>>(2*d)) & (board>>(3*d))) for d in range(1, 30))
    initial = 0
    for p in range(45):
        initial = advance(anchor, p, initial)
    lines = []
    def split(point, past, bans, need):
        code = past - anchor
        term = (f"classify backScore (fun _ => false) Back.rows {90-point} {point} "
                f"{past} {bans} {code} {need} = true")
        if point == 52:
            proof = "by decide +kernel"
        else:
            off = split(point+1, past, bans, need)
            args = (f"(score := backScore) (accept := fun _ => false) (table := Back.rows) "
                    f"(left := {89-point}) (point := {point}) (prior := {past}) "
                    f"(banned := {bans}) (code := {code}) (need := {need-1})")
            if bans & (1 << point):
                proof = f"classify_blocked {args} (by decide +kernel) {off}"
            else:
                chosen = past | (1 << point)
                on = split(point+1, chosen, advance(chosen, point, bans), need-1)
                proof = f"classify_split {args} {off} {on}"
        label = f"case{t}x{len(lines)}"
        lines.append(f"private theorem {label} : {term} := {proof}")
        return label
    root = split(45, anchor, initial, limit+1)
    lines += [f"private theorem check{t} : SuffixSearch.rightCheck backScore Back.rows {40-limit} {anchor} = true := by",
        f"  have bans : PrefixCatalogue.bans Back.rows {anchor} 45 = {initial} := by decide +kernel",
        f"  simpa only [SuffixSearch.rightCheck, bans] using {root}",
        f"theorem upper{t} : Ceiling {t} {limit} :=",
        f"  ceiling_of_check (by decide) (by decide) back_valid Back.rows check{t}",
        f"theorem attained{t} : Attained {t} {limit} := ",
        f"  ⟨({board} : Nat).testBit, PackedFree.sound 90 {board} (by decide +kernel),",
        "    by decide +kernel, by decide +kernel⟩"]
    name = f"SharpTail14Case{t}"
    emit(name, [scores], lines)
    return name

with ThreadPoolExecutor(max_workers=2) as pool:
    cases = list(pool.map(verify, data))
root = "SharpTail14Complete"
body = ["theorem right_le18 {s : Nat → Bool} (legal : Free s 90) (tail : count s 22 23 = 14) :",
    "    count s 45 45 ≤ 18 := by",
    "  have half : Free s 45 := by", "    intro a d pos room", "    exact legal a d pos (by omega)",
    "  have options := TwoBlockCensus.Last14.member half tail",
    "  unfold TwoBlockCensus.Last14.tails at options",
    "  simp only [List.mem_cons, List.not_mem_nil, or_false] at options",
    "  rcases options with " + " | ".join(f"c{i}" for i in range(12))]
for i, row in enumerate(data):
    body += [f"  · exact Nat.le_trans (upper{row['tail']} s legal c{i}) (by decide)"]
body += ["theorem total_le39 {s : Nat → Bool} (legal : Free s 90) (first : count s 0 45 = 21)",
    "    (tail : count s 22 23 = 14) : count s 0 90 ≤ 39 := by",
    "  have bound := right_le18 legal tail", "  have split := count_append s 0 45 45", "  omega"]
emit(root, ["Tail14Classified", *cases], body)
names = [(root, space+"."+n) for n in ("right_le18", "total_le39")]
for name, row in zip(cases, data):
    names += [(name, space+"."+p+str(row["tail"])) for p in ("upper", "attained")]
audit = stock.audit(build, "AuditSharpTail14", names)
receipt = dict(run=os.environ["GITHUB_RUN_ID"], worker=os.environ["GITHUB_SHA"], compiler=version,
               source_command=sys.argv, tail_classification=archive, sharp_maxima={r["tail"]:r["right_max"] for r in data},
               checked_physical_families=original["profiles"], axioms=audit, exit_status=0)
(build / "sharp-tail14-stock.json").write_text(json.dumps(receipt, indent=2)+"\n")
print(json.dumps(receipt), flush=True)
