"""Render the four conditional interval certificates from checked rank source data."""
import json
import re
from pathlib import Path

WORKER = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
REDUCTION = "OeisA247824.conjecture_2.R2.H2.R1.H1.R1"
TABLE = "ForwardRanks854.Table"
TRAJECTORY = "W854.Interval"
DEPTH = "set_option maxRecDepth 250000 in\n"
LIMITS = DEPTH + "set_option maxHeartbeats 0 in\n"


def read(path):
    return (WORKER / path).read_text(encoding="utf-8")


def drop_module_commands(source):
    source = re.sub(r"^import [^\n]+\n", "", source, flags=re.M)
    return re.sub(r"^#print axioms [^\n]+\n?", "", source, flags=re.M).strip()


def required_donor(source):
    source = drop_module_commands(source)
    # These are independent numerical examples from the earlier prime-count problem.
    # The forward trajectories use the donor's general prime-count identity instead.
    source = re.sub(r"set_option maxRecDepth 100000 in\ndef size2399.*?(?=theorem pi_from_fc)",
                    "", source, flags=re.S)
    return re.sub(r"set_option maxRecDepth 100000 in\ntheorem pi3330466.*?(?=end H2TargetRank)",
                  "", source, flags=re.S)


def table_intro(source):
    head = source[source.index("namespace " + TABLE):source.index("def r0")]
    head = head.replace("set_option maxRecDepth 250000\n", "", 1)
    return re.sub(r"^theorem ", DEPTH + "theorem ", head, flags=re.M)


def block_source(table, index, first_block, seed):
    pattern = rf"^def r{index} : [^\n]+\ntheorem b{index} : [^\n]+\ntheorem e{index} : [^\n]+"
    original = re.search(pattern, table, flags=re.M)[0]
    before = f" e{index-1} (by decide +kernel)" if index else " initial (by decide +kernel)"
    after = " seed (by decide +kernel)" if index == first_block else f" (e{index-1} seed) (by decide +kernel)"
    assert before in original
    result = original.replace(before, after)
    result = result.replace(f"theorem b{index} :", f"{DEPTH}theorem b{index} {seed} :")
    result = result.replace(f"theorem e{index} :", f"{DEPTH}theorem e{index} {seed} :")
    return result.replace(f":= b{index} (", f":= b{index} seed (")


def query_source(table, query, seed):
    name = f"q{query['k']}_{query['iteration']}"
    block = query["block"]
    original = re.search(rf"^theorem {name} : [^\n]+\n  read [^\n]+", table, flags=re.M)[0]
    result = original.replace(f"theorem {name} :", f"{DEPTH}theorem {name} {seed} :")
    return result.replace(f"(b{block} (", f"(b{block} seed (")


def trajectory_source(k, queries, phase, seed):
    index = k-16
    start, stop = phase["start"][index], phase["stop"][index]
    own = sorted((q for q in queries if q["k"] == k), key=lambda q: q["iteration"])
    count = len(own)
    assert count == phase["steps"][index]
    goal = f"{stop} ≤ (step {k})^[{count}] {start}"
    if not own:
        return f"theorem slope{k} : {goal} := le_rfl"
    values = ",".join(str(q["rank"] + 1) for q in own)
    ranks = ", ".join(f"(q{k}_{q['iteration']} seed).ge" for q in own)
    return (
        f"def v{k} : List ℕ := [{values}]\n\n"
        f"{LIMITS}theorem slope{k} {seed} : {goal} := by\n"
        f"  have rows : AllRanks (requirements {k} {start} v{k}) :=\n"
        f"    ⟨{ranks}, trivial⟩\n"
        f"  have good := fromRanks {k} v{k} (a := {start}) (by decide +kernel) (allRanks_sound rows)\n"
        f"  exact (show {stop} ≤ lastFrom {start} v{k} from by decide +kernel).trans\n"
        f"    (follow {k} v{k} (a := {start}) (start := {start}) le_rfl good)"
    )


def conclusion(number, group, first, phase):
    pieces = [
        f"end {TRAJECTORY}\n\nopen {TABLE} {TRAJECTORY} in",
        "/-- The rank seam and the trajectories through this sieve interval. -/",
        f"theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H{number} := by",
    ]
    start, count = first["A"], first["start"]
    if number == 1:
        pieces.append("  have seed : F 0 = 0 := initial")
    else:
        argument = group["starting_strict_prime_argument"]
        pieces.extend([
            "  intro previous",
            f"  have seed : F {start} = {count} := by",
            f"    have rank := read (n := {argument}) (i := {start}) (c := F {start}) rfl (by decide)",
            "    omega",
        ])
    if number < 4:
        pieces.append("  refine ⟨finishSeam seed, ?_⟩")
    pieces += ["  intro k lo hi", "  interval_cases k"]
    for k, size in zip(range(16,20), phase["steps"]):
        pieces.append(f"  · exact slope{k}" + (" seed" if size else ""))
    return "\n".join(pieces) + "\n"


def render(number, group, data, phase, source):
    first_index, end_index = group["first_block"], group["one_past_last_block"]
    blocks = data["segments"][first_index:end_index]
    first, last = blocks[0], blocks[-1]
    queries = [q for q in data["queries"] if first_index <= q["block"] < end_index]
    seed = f"(seed : F {first['A']} = {first['start']})"
    donor = source["rank/SegmentDonor.lean"]
    table = source["rank/RankTable.lean"]
    imports = "\n".join(re.findall(r"^import \S+$", donor, re.M))
    marker = f"""import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1
{imports}

/-!
# Forward rank interval {number}

The interval proof computes its boundary and every prime rank used by the
registered forward trajectories. The counterexample is due to Khai-Hoan
Nguyen-Dang, with the forward reduction by @Wrosoly and the segmented sieve
and modular bit count by @tushargupta-hy. Each successive interval uses the
physical boundary rank certified by its predecessor.
-/"""
    modules = [marker, required_donor(donor)]
    modules += [drop_module_commands(source[p]) for p in (
        "rank/SegmentRanks.lean", "lean/Forward.lean", "lean/Trajectory.lean")]
    result = "\n\n".join(modules) + "\n\n" + table_intro(table)
    statements = [block_source(table, b["index"], first_index, seed) for b in blocks]
    statements += [query_source(table, q, seed) for q in queries]
    if number < 4:
        arg, rank = group["terminal_strict_prime_argument"], group["terminal_strict_prime_count"]
        statements.append(
            f"theorem finishSeam {seed} : Nat.primeCounting' {arg} = {rank} :=\n"
            f"  read (n := {arg}) (e{last['index']} seed) (by decide)"
        )
    statements += [f"end {TABLE}", f"namespace {TRAJECTORY}\nopen W854.Forward {TABLE}"]
    statements += [trajectory_source(k, queries, phase, seed) for k in range(16,20)]
    return result + "\n\n".join(statements) + "\n\n" + conclusion(number, group, first, phase)


if __name__ == "__main__":
    data = json.loads(read("rank/intervals.json"))
    groups = json.loads(read("rank/relative/partition.json"))["partitions"]
    phases = json.loads(read("rank/relative/phases.json"))["phase_rows"]
    modules = ["rank/SegmentDonor.lean", "rank/SegmentRanks.lean", "rank/RankTable.lean",
               "lean/Forward.lean", "lean/Trajectory.lean"]
    source = {p: read(p) for p in modules}
    (HERE / "proofs").mkdir(exist_ok=True)
    for number, (group, phase) in enumerate(zip(groups, phases), start=1):
        content = render(number, group, data, phase, source)
        output = HERE / "proofs" / f"{REDUCTION}.H{number}.lean"
        with output.open("w", encoding="utf-8", newline="\n") as handle:
            handle.write(content)
        assert output.stat().st_size <= 512 * 1024
