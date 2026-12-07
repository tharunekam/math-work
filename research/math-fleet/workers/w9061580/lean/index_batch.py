"""Produce a staged certificate using the independently checked directly indexed base."""

import argparse
import os
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIRST = 19658
SIZE = 48
target_type = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1"


def prefix_clause(count):
    mask = lambda lits, s: sum(1 << abs(lit) for lit in set(lits) if (lit > 0) == s)
    learned = 0
    with (HERE.parent / "sat/h1-15-fixed-small.lrat").open() as src:
        for line in src:
            row = line.split()
            if row[1] == "d":
                continue
            learned += 1
            if learned == count:
                lits = list(map(int, row[1:row.index("0")]))
                return mask(lits, True), mask(lits, False)
    raise ValueError("Missing LRAT prefix")


def engine():
    s = (HERE / "Batch.lean.inc").read_text()
    s = s[:s.index("private def rowAt")] + s[s.index("private structure Archive"):]
    s = s.replace("Valid v base", "(∀ j, (indexClause j).Holds v)")
    s = s.replace("ClausesHold v ", "AllRows v ").replace("rowAt_holds", "rowPick_holds").replace("rowAt rs", "rowPick rs")
    s = s.replace("private structure Archive", "private def AllRows (v : Nat → Bool) (rs : List Clause) := ∀ c ∈ rs, c.Holds v\n\nprivate structure Archive")
    a, b = s.index("private def initialArchive"), s.index("private def archiveRead")
    s = s[:a] + "private def archive0 : Archive := ⟨19658, indexClause, fun _ h => h⟩\n\n" + s[b:]
    s = s.replace("if i < a.nextId then a.read i else rowPick", "if i < 19658 then indexClause i else if i < a.nextId then a.read i else rowPick")
    s = s.replace("  · exact a.sound v h i\n  · exact rowPick_holds rs hr _", "  · exact h i\n  · split\n    · exact a.sound v h i\n    · exact rowPick_holds rs hr _")
    s = s.replace("private def extendArchive (d : Array Nat) (a : Archive) (xs : List Nat)", "private def extendArchive (d : Array Nat) (a : Archive) (n : Nat) (xs : List Nat)")
    s = s.replace("nextId := a.nextId + xs.length", "nextId := n")
    s = s.replace("archiveRead a (a.nextId + xs.length) rows.val", "archiveRead a n rows.val")
    return s


def project_free(text, narrow):
    parent = os.environ.get("FLEET107_PARENT")
    canonical = (Path(parent) if parent else next((HERE.parents[1] / "ops").glob("*.lean"))).read_text()
    declaration = canonical.split("def H1 : Prop :=", 1)[1].split("\n\n", 1)[0]
    scope = target_type.removesuffix(".H1")
    imports = "import Std\n"
    if narrow:
        imports = "prelude\n" + "".join(f"import {n}\n" for n in (
            "Init.Omega", "Init.Conv", "Init.Classical", "Init.Data.Fin.Lemmas",
            "Init.Data.Array.Lemmas", "Init.Data.Nat.Bitwise.Lemmas", "Init.Data.Fin.Fold",
        ))
    imports += f'namespace {scope}\nlocal notation "ℕ" => Nat\ndef H1 : Prop :=' + declaration + f"\nend {scope}\n"
    text = text.split("\n", 1)[1].replace("(lt_trans ", "(Fin.lt_trans ")
    if narrow:
        text = text.replace(
            "  unfold resolve\n  split\n  · exact holds_cut _ hb ha\n  · exact holds_cut _ ha hb",
            "  by_cases h : a.pos &&& b.neg = 0\n"
            "  · simpa [resolve, h] using (holds_cut (pivotIndex (b.pos &&& a.neg)) hb ha)\n"
            "  · simpa [resolve, h] using (holds_cut (pivotIndex (a.pos &&& b.neg)) ha hb)",
        )
    return imports + text


def generate(source, output, count, group, free, narrow):
    s = source.read_text()
    num = s.index("namespace Fleet107\n\n/-- The table stores")
    tree = s.index("namespace Fleet107\n\ninductive ClauseTree", num)
    text = s[:tree] + engine()
    data = s.index("namespace Fleet107\n\ndef parentDictionary", tree)
    block_count = (count + SIZE - 1) // SIZE
    stop = s.index(f"def stepBlock{block_count} :", data) if count < 5484 else s.index("def proofBlocks :", data)
    text += s[data:stop] + "end Fleet107\nnamespace Fleet107\n"
    opts = "set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\n"
    checkpoint = "by\n  apply Subtype.mk\n  conv => rhs; reduce"
    stage = 0
    for start in range(0, block_count, group):
        end = min(block_count, start + group)
        labels = [f"stepBlock{k}" for k in range(start, end)]
        if count < 5484 and count % SIZE and end == block_count:
            labels[-1] = f"({labels[-1]}.take {count % SIZE})"
        names = " ++ ".join(labels)
        text += opts + f"private def archive{stage+1} : Archive :=\n"
        stop_id = FIRST + min(count, end * SIZE)
        text += f"  extendArchive parentDictionary archive{stage} {stop_id} ({names}) ({checkpoint})\n"
        stage += 1
    last = FIRST + count - 1
    p, n = prefix_clause(count)
    expected = "empty" if p == n == 0 else f"⟨{hex(p)}, {hex(n)}⟩"
    text += opts + f"private theorem finalRow : archive{stage}.read {last} = {expected} := by decide +kernel\n"
    if count == 5484:
        text += "theorem archive_refutes (v : Nat → Bool) (h : ∀ i, (indexClause i).Holds v) : False := by\n"
        text += f"  exact no_empty (finalRow ▸ archive{stage}.sound v h {last})\nend Fleet107\n"
        text += f"theorem OMA.solution : {target_type} := by\n  apply OMA.E107FiniteBridge.target_of_normalized_unsat\n"
        text += "  intro h u H hf\n  exact Fleet107.archive_refutes _ (Fleet107.indexClause_holds H hf)\n"
    else:
        text += "#print axioms finalRow\nend Fleet107\n"
    if free:
        text = project_free(text, narrow)
    output.write_text(text)
    print(f"{count} real learned rows in {stage} checkpoints; {len(text.encode())} bytes; last ID {last}; expected {expected}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--prefix", type=int, default=5484)
    parser.add_argument("--blocks-per-batch", type=int, default=2)
    parser.add_argument("--project-free", action="store_true")
    parser.add_argument("--narrow", action="store_true")
    a = parser.parse_args()
    if a.blocks_per_batch < 1 or not (0 < a.prefix <= 5484):
        parser.error("Invalid row or block count")
    generate(a.source, a.output, a.prefix, a.blocks_per_batch, a.project_free or a.narrow, a.narrow)
