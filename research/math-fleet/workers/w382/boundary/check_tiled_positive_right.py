"""Check the two original positive supports with the certified 20-site capacity oracle."""
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "census"))
from masked_partition_project import prepare
from dense_scores import emit_scores


def run(build, prior, executable, fixture=None):
    source = json.loads((HERE / "direct/positive-kernel.json").read_bytes())
    assert [row["mask"] for row in source] == [32643564355584, 32676572561408]
    indices = range(len(source)) if fixture is None else [fixture]
    space = "Erdos142Interval90.SuffixSearch.PositiveProbe"
    stock, version, caps, _, _ = prepare(build, prior, executable, "PositiveContinuation", space)

    def emit(name, dependencies, declarations):
        lines = ["import " + dep for dep in dependencies] + ["", "namespace " + space,
            "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
            "open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.DensePopulation",
            "open Erdos142Interval90.Fibre21", "set_option maxRecDepth 131072",
            "set_option maxHeartbeats 0", ""] + declarations + ["end " + space, ""]
        (build / (name + ".lean")).write_text("\n".join(lines), encoding="utf-8", newline="\n")
        stock.kernel(build, name)

    scores = "Positive90CheckedScores"
    emit_scores(scores, caps, emit, "PositiveContinuation")
    receipts = []
    for i in indices:
        row = source[i]
        word = row["mask"]
        assert row["population"] == 21 and 0 < word < 2**45
        name = f"Positive90Case{i}"
        target = "result" + str(i)
        emit(name, [scores], [
            f"private theorem closed : continuation backScore Back.rows {word} = true := by decide +kernel",
            f"theorem {target} {{s : Nat → Bool}} (free : Free s 90) (size : count s 0 45 = 21)",
            f"    (retained : ∀ i < 45, (Nat.testBit {word}) i = true → s i = true) : count s 0 90 ≤ 40 := by",
            f"  apply upper_of_support free size (anchor := {word}) (by decide) ?_ back_valid Back.rows closed",
            "  intro i on",
            "  by_cases inside : i < 45",
            "  · exact retained i inside on",
            f"  · have small : {word} < 2^45 := by decide",
            f"    have off : ({word} : Nat).testBit i = false := Nat.testBit_lt_two_pow",
            "      (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 45 ≤ i)))",
            "    exact False.elim (Bool.noConfusion (on.symm.trans off))"])
        audit = stock.audit(build, f"Positive90Audit{i}",
            [(name, space + "." + target), (scores, space + ".back_valid"),
             ("PositiveContinuation", "Erdos142Interval90.Fibre21.upper_of_support")])
        commands = {}
        for module in (scores, name, f"Positive90Audit{i}"):
            commands[module] = json.loads((build / (module + ".command")).read_bytes())
        record = dict(worker=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"],
                      compiler=version, fixture=row, theorem=space+"."+target,
                      commands=commands, axioms=audit, exit_status=0)
        (build / f"positive-kernel-{i}.json").write_text(json.dumps(record, indent=2)+"\n")
        receipts.append(record)
        print(json.dumps(record), flush=True)
    if fixture is not None:
        (build / "positive-kernel.json").write_text(json.dumps(receipts[0], indent=2)+"\n")


if __name__ == "__main__":
    run(*(Path(value).resolve() for value in sys.argv[1:4]),
        int(sys.argv[4]) if len(sys.argv) == 5 else None)
