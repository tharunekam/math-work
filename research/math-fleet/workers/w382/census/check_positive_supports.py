"""Compile positive right-side obstructions on the original 90 sites with the ordinary kernel."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "boundary"))
from masked_partition_project import prepare
from dense_scores import emit_scores
from rank20_kernel import score_twenty

build, prior, binary = (Path(s).resolve() for s in sys.argv[1:4])
data = json.loads((HERE / "positive-continuation-supports.json").read_bytes())
namespace = "Erdos142Interval90.PositiveSupport"
stock, version, caps, small, _ = prepare(build, prior, binary, "PositiveContinuation", namespace)


def emit(name, imports, lines):
    header = ["import " + module for module in imports] + ["", "namespace " + namespace,
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.DensePopulation",
        "open Erdos142Interval90.Fibre21", "set_option maxRecDepth 131072", "set_option maxHeartbeats 0", ""]
    (build / (name + ".lean")).write_text("\n".join(header + lines + ["end " + namespace, ""]),
                                         encoding="utf-8", newline="\n")
    stock.kernel(build, name)


base = "PositiveSupportScores"
emit_scores(base, caps, emit, "PositiveContinuation")
triples = [[(sum(1 << (p-k*d) for k in range(3)), 1 << (p+d))
            for d in range(1, min(p//2, 89-p)+1)] for p in range(90)]


def compile_one(index):
    record = data["supports"][index]["certificate"]
    anchor = record["anchor"]
    initial = 0
    for p in range(45):
        for required, last in triples[p]:
            if last >= 1 << 45 and anchor & required == required:
                initial |= last
    budget = 1200
    tag = f"{index:02}"
    lines = []
    def search(p, prior, banned, need):
        assert need > 0
        length = 90-p
        available = ((1 << length)-1) ^ ((banned >> p) & ((1 << length)-1))
        if not length or (length < len(caps) and caps[length] < need) or score_twenty(length, available, small) < need:
            return 1, None
        off = (p+1, prior, banned, need)
        total, tree = search(*off)
        children = [(off, tree)]
        if not banned & (1 << p):
            on = prior | (1 << p)
            advanced = banned
            for required, last in triples[p]:
                if on & required == required:
                    advanced |= last
            state = (p+1, on, advanced, need-1)
            visits, tree = search(*state)
            total += visits
            children.append((state, tree))
        total += 1
        return total, children if total > budget else None

    def prove(state, tree):
        p, prior, banned, need = state
        code = prior - anchor
        statement = (f"classify backScore (fun _ => false) Back.rows {90-p} {p} "
                     f"{prior} {banned} {code} {need} = true")
        if tree is None:
            proof = "by decide +kernel"
        else:
            children = [prove(st, child) for st, child in tree]
            args = (f"(score := backScore) (accept := fun _ => false) (table := Back.rows) "
                    f"(left := {89-p}) (point := {p}) (prior := {prior}) (banned := {banned}) "
                    f"(code := {code}) (need := {need-1})")
            if len(children) == 1:
                proof = f"AvailabilityCatalogue.classify_blocked {args} (by decide +kernel) {children[0]}"
            else:
                proof = f"AvailabilityCatalogue.classify_split {args} {children[0]} {children[1]}"
        name = f"step{tag}x{len(lines):04}"
        lines.append(f"private theorem {name} : {statement} := {proof}")
        return name

    state = (45, anchor, initial, 20)
    visits, tree = search(*state)
    assert visits == record["nodes"]
    root = prove(state, tree)
    checked = "checked" + tag
    bound = "right" + tag
    lines.extend([f"theorem {checked} : continuation backScore Back.rows {anchor} = true := by",
        f"  have bans : initialBans {anchor} = {initial} := by decide +kernel",
        f"  simpa only [continuation, bans] using {root}",
        f"theorem {bound} {{s : Nat → Bool}} (free : Free s 90)",
        f"    (contains : ∀ i : Nat, ({anchor} : Nat).testBit i = true → s i = true) :",
        f"    count s 45 45 ≤ 19 := right_le_of_support free (by decide) contains back_valid Back.rows {checked}"])
    name = "PositiveSupport" + tag
    emit(name, [base], lines)
    return name, bound, visits


with ThreadPoolExecutor(max_workers=2) as pool:
    proved = list(pool.map(compile_one, range(len(data["supports"]))))
assert len(proved) == 72
audit = stock.audit(build, "AuditPositiveSupports", [(name, namespace + "." + bound) for name, bound, _ in proved])
record = dict(worker=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"], compiler=version,
              command=sys.argv, supports=len(proved), actual_right_search_nodes=sum(row[2] for row in proved),
              right_ceiling=19, axioms=audit, exit_status=0)
(build / "positive-supports-stock.json").write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record), flush=True)
