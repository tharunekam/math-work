"""Compile positive right-side obstructions on the original 90 sites with the ordinary kernel."""
import argparse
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

args = argparse.ArgumentParser(description=__doc__)
args.add_argument("build", type=Path)
args.add_argument("prior", type=Path)
args.add_argument("compiler", type=Path)
args.add_argument("--translated", action="store_true")
options = args.parse_args()
build, prior, binary = [path.resolve() for path in (options.build, options.prior, options.compiler)]
prefix = "TranslatedSupport" if options.translated else "PositiveSupport"
core_module = "TranslatedBoundary" if options.translated else "PositiveContinuation"
filename = "translated-boundary.json" if options.translated else "positive-continuation-supports.json"
data = json.loads((HERE / filename).read_bytes())
namespace = "Erdos142Interval90." + prefix
stock, version, caps, small, _ = prepare(build, prior, binary, core_module, namespace)


def emit(name, imports, lines):
    header = ["import " + module for module in imports] + ["", "namespace " + namespace,
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.DensePopulation",
        "open Erdos142Interval90.Fibre21", "set_option maxRecDepth 131072", "set_option maxHeartbeats 0", ""]
    (build / (name + ".lean")).write_text("\n".join(header + lines + ["end " + namespace, ""]),
                                         encoding="utf-8", newline="\n")
    stock.kernel(build, name)


base = prefix + "Scores"
emit_scores(base, caps, emit, core_module)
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
    exports = [bound]
    if options.translated:
        support = data["supports"][index]["core"]
        fixture = data["measurement"]["leading"][index]
        assert support == fixture["core"]
        word, offset = fixture["example"]
        assert offset in (-1, 1)
        center = 45 + offset
        translated = "core" + tag
        example = "example" + tag
        lines += [f"theorem {translated} : TranslatedBoundary.Obstructs {support} 19 :=",
            f"  TranslatedBoundary.of_continuation (anchor := {anchor}) (by decide) (by decide +kernel)",
            f"    back_valid Back.rows {checked}",
            f"theorem {example} {{s : Nat → Bool}} (free : Free s 90)",
            f"    (same : mask s 0 45 = {word}) : count s 45 45 ≤ 19 := by",
            f"  have sites := TranslatedBoundary.present_of_mask (support := {support}) (center := {center})",
            "    same (by decide) (by decide +kernel)"]
        if offset < 0:
            lines += [f"  apply TranslatedBoundary.earlier free {translated} (by decide) sites",
                "  have actual := mask_testBit s 0 45 44 (by decide)",
                "  rw [same, Nat.zero_add] at actual",
                f"  have bit : ({word} : Nat).testBit 44 = true := by decide",
                "  have occupied := actual.symm.trans bit",
                "  change (if s 89 then 1 else 0) + 0 ≤ (if s 44 then 1 else 0) + 0",
                "  rw [occupied]", "  split <;> decide"]
        else:
            lines += [f"  apply TranslatedBoundary.later free {translated} (by decide) (by decide) sites",
                "  have absent : s 45 = false := by", "    apply Bool.eq_false_iff.mpr", "    intro on",
                "    have zero := Boundary.bans_clear free (j := 0) (by decide) on 22",
                "    rw [same] at zero",
                f"    have hit : (Boundary.bans {word} 22).testBit 0 = true := by decide +kernel",
                "    exact Bool.noConfusion (hit.symm.trans zero)",
                "  change (if s 45 then 1 else 0) + 0 = 0", "  rw [absent]"]
        exports += [translated, example]
    name = prefix + tag
    emit(name, [base], lines)
    return name, exports, visits


with ThreadPoolExecutor(max_workers=2) as pool:
    proved = list(pool.map(compile_one, range(len(data["supports"]))))
assert len(proved) == (8 if options.translated else 72)
declarations = [(module, namespace + "." + name) for module, names, _ in proved for name in names]
if options.translated:
    declarations.extend((core_module, "Erdos142Interval90.TranslatedBoundary." + name)
                        for name in ("of_reflected", "of_continuation", "present_of_mask", "window", "earlier", "later"))
audit = stock.audit(build, "Audit" + prefix + "s", declarations)
record = dict(worker=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"], compiler=version,
              command=sys.argv, supports=len(proved), actual_right_search_nodes=sum(row[2] for row in proved),
              right_ceiling=19, axioms=audit, exit_status=0)
receipt_name = "translated-boundary-stock.json" if options.translated else "positive-supports-stock.json"
(build / receipt_name).write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record), flush=True)
