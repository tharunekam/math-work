"""Check an exact conditioned half-interval capacity and the necessity of each supporting site."""
import argparse
import json
import os
from pathlib import Path

from check_positive_fibre_resolution import HERE, check_case, prepare

DATA = HERE / "matrix/central-compatibility/sharp-capacities"


def check(build, prior, executable, core):
    stock, version = prepare(build, prior, executable, "CentralCapacity")
    record = json.loads((DATA / f"core{core}.json").read_bytes())
    certificate = check_case(build, stock, f"core{core}", DATA)
    assert certificate["completions"] == [] and certificate["core"] == core
    demand = certificate["demand"]
    sites = [j for j in range(45) if core >> j & 1]
    assert sites == [j for j, _ in record["necessity"]]

    def witness(right, left, population):
        board = left | (right << 45)
        assert 0 <= left < 2**45 and left.bit_count() == population
        assert not any(board & (board >> d) & (board >> (2*d)) & (board >> (3*d))
                       for d in range(1, 30))
        return f"(of_word {board} {right} {population} (by decide +kernel) (by decide +kernel) (by decide +kernel))"

    name = "SharpCore" + str(core)
    space = "Erdos142Interval90." + name
    first = witness(core, record["lower"], demand-1)
    deletions = f"(deletion_nil {core} {demand})"
    for j, left in reversed(record["necessity"]):
        right = core - 2**j
        attains = witness(right, left, demand)
        deletions = f"(deletion_cons (j := {j}) {attains} {deletions})"
    lines = ["import CentralCapacity", "import "+certificate["module"], "", "namespace "+space,
             "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TruthColumns",
             "open Erdos142Interval90.CentralCapacity",
             f"theorem upper {{s : Nat → Bool}} (free : Free s 90) (core : mask s 45 45 &&& {core} = {core}) :",
             f"    count s 0 45 ≤ {demand-1} := by",
             f"  have h := strict_upper {certificate['namespace']}.alternatives free core",
             "  omega",
             f"theorem attained : Attains {core} {demand-1} := {first}",
             f"theorem every_deletion : EveryDeletion {core} {demand} {sites} :=",
             "  " + deletions, "end "+space, ""]
    (build/(name+".lean")).write_text("\n".join(lines), encoding="utf-8", newline="\n")
    stock.kernel(build, name)
    exports = [(name, space+"."+n) for n in ("upper", "attained", "every_deletion")]
    report = dict(compiler=version, run=os.environ["GITHUB_RUN_ID"], worker=os.environ["GITHUB_SHA"],
                  core=core, sites=sites, sharp_capacity=demand-1, deletion_witnesses=len(sites),
                  resolution=certificate, axioms=stock.audit(build, name+"Audit", exports),
                  exit_status=0)
    (build/(name+".json")).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for arg in ("build", "prior", "executable"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("core", type=int)
    args = parser.parse_args()
    check(args.build.resolve(), args.prior.resolve(), args.executable.resolve(), args.core)
