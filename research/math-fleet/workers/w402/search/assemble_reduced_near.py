"""Assemble the five reduced graph candidates without changing any registered statement."""
from argparse import ArgumentParser
from hashlib import sha1, sha256
import json
from pathlib import Path
import re

from pack_growth_bank import compact
from pack_retained_blocks import direct_table, rows


PAGE = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem page0"
COMPLETE = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem complete"


def balanced_reversal(witnesses, left, right, indent):
    pad = " " * indent
    if right == left + 1:
        w = witnesses[left]
        values = ",".join(map(str, w["names"]))
        return pad + f'if i = {w["row"]} then some ({w["target"]}, [{values}]) else none'
    mid = (left + right) // 2
    return (pad + f'if i < {witnesses[mid]["row"]} then\n'
            + balanced_reversal(witnesses, left, mid, indent + 2)
            + "\n" + pad + "else\n" + balanced_reversal(witnesses, mid, right, indent + 2))


def assemble(distance, six, original, reduced, plan):
    if distance == 6:
        return reduced
    prefix = reduced[:reduced.index("private theorem join {P")]
    copy = six.index("private def copyReversed")
    keep = six.index("private def survivor", copy)
    db = six.index("private def retainedDB", keep)
    pages = six.index(PAGE, db)
    induction = six.index("private theorem row_impossible", pages)
    finish = six.index(COMPLETE, induction)
    end = six.index("end Erdos64ShellCycles.ShellDistance6", finish)
    check = "directMatrixGrowthGuard" if distance <= 4 else "shellGrowthGuard"
    fuel, = re.findall(r"apply enhancedMaskedRow_sound \(\w+ matrixProgram growthWord (\d+) 21\)", original)

    def specialize(s):
        for before, after in (
                ("G.dist a b = 6", f"G.dist a b = {distance}"),
                ("shellGrowthGuard matrixProgram growthWord 9 21", f"{check} matrixProgram growthWord {fuel} 21"),
                ("retainedMask 6 21", f"retainedMask {distance} 21"),
                ("retained_encoded 6 21", f"retained_encoded {distance} 21"),
                ("witness 6 21", f"witness {distance} 21"),
                ("matrixProgram growthWord 9 removed", f"matrixProgram growthWord {fuel} removed")):
            s = s.replace(before, after)
        return s

    mask = sum(1 << i for a, b in plan["live_ranges"] for i in range(a, b + 1))
    live = f"private def survivor (i : ℕ) : Bool := (0x{mask:x} : ℕ).testBit i\n\n"
    ws = plan["witnesses"]
    if [w["row"] for w in ws] != sorted({w["row"] for w in ws}):
        raise ValueError("witnesses must be unique and sorted")
    rev = ("private def reversal (i : ℕ) : Option (ℕ × List ℕ) :=\n"
           + balanced_reversal(ws, 0, len(ws), 2) + "\n\n")
    number = plan["source_rows"]
    ground = original[original.index(PAGE):original.index("private theorem allRows", original.index(PAGE))]
    join, = re.findall(r"  simpa using (\(append[^\n]+\)) i\n\nset_option maxRecDepth", original)
    proof = specialize(six[induction:finish]).replace("1049", str(number)).replace("(append page0 page1)", join)
    labels = "[" + ",".join(map(str, range(distance + 1))) + "]"
    main = specialize(six[finish:end]).replace("1048", str(number - 1)).replace("[0,1,2,3,4,5,6]", labels)
    if distance <= 4:
        proof = proof.replace("(noCycle : ¬ Dyadic G) :", "(noCycle : ¬ Dyadic G)\n"
                              "    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False) :")
        proof = proof.replace("shellGrowthGuard_sound G", "directMatrixGrowthGuard_sound G")
        proof = proof.replace("world.atA world.atB world.near\n          cap",
                              "world.atA world.atB world.near independent\n          cap")
        before = ("  obtain ⟨p,_,geod⟩ := (connected a b).exists_path_of_dist\n"
                  "  have length := geod.trans distance")
        after = ("  apply original_short_case G connected distance (by decide) floor ordinary atA atB near\n"
                 "  intro K _ reachable same floorK rest left right adjacent independent\n"
                 "  obtain ⟨p,_,geod⟩ := reachable.exists_path_of_dist\n  have length := geod.trans same")
        main = main.replace(before, after)
        main = main.replace("row_impossible G floor cap noCycle ", "row_impossible K floorK cap noCycle independent ")
        main = main.replace("⟨distance, ordinary, atA, atB, near⟩ ys ready",
                            "⟨same, rest, left, right, adjacent⟩ ys ready")
    ending = original[original.rindex("\nend Erdos64"):]
    return (prefix + specialize(six[copy:keep]) + live + rev + specialize(six[db:pages])
            + ground + proof + main.rstrip() + "\n" + ending)


def run(worker, out):
    reference, = json.loads((worker / "checker/reversed-six-clean.json").read_bytes())["targets"]
    original_six = (worker / reference["source"]).read_bytes()
    if sha256(original_six).hexdigest() != reference["sha256"]:
        raise ValueError("the original distance-six schema differs")
    six = original_six.decode()
    results = []
    for d in range(2, 7):
        file = f"checker/near-reversals/distance-{d}.json" if d < 6 else "checker/distance-six-reversed-copies.json"
        plan = json.loads((worker / file).read_bytes())
        if d == 6:
            source = six
        else:
            raw = (worker / "corrected-packet" / plan["target"]).read_bytes()
            if sha256(raw).hexdigest() != plan["sha256"]:
                raise ValueError("registered original differs")
            source = raw.decode()
        _, blocks, _, _ = rows(source, plan)
        start, end = source.index("private def blockLengthData"), source.index("private def baseData")
        reduced, _ = compact(source[:start] + direct_table(blocks) + source[end:], plan)
        candidate = assemble(d, six, source, reduced, plan)
        old_statement, = re.findall(r"^theorem OMA.solution : .*$", source, flags=re.M)
        new_statement, = re.findall(r"^theorem OMA.solution : .*$", candidate, flags=re.M)
        data = candidate.encode()
        if (old_statement != new_statement or len(data) > 524288
                or re.search(r"\b(?:admit|sorry|axiom)\b", candidate)):
            raise ValueError("source no longer meets the original theorem or size checks")
        results.append({"distance":d, "path":plan["target"], "sha256":sha256(data).hexdigest(),
                        "blob":sha1(f"blob {len(data)}\0".encode() + data).hexdigest(),
                        "bytes":len(data), "statement":new_statement})
        if out:
            target = out / plan["target"]
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    if results != json.loads((worker / "checker/reduced-near-manifest.json").read_bytes()):
        raise ValueError("new sources differ from the independent byte-level reproduction")
    return results


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("worker", type=Path)
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    print(json.dumps(run(args.worker.resolve(), args.output), indent=2))
