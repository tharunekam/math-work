"""Derive reusable total bounds from all 33 original physical suffix theorems."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import sys

from check_anchored_classes import install, ORIGINAL_NAMESPACE
from native_project import configure

HERE = Path(__file__).resolve().parent
NAMESPACE = "Erdos142Interval90.SparsePopulation"
OPEN = ["open FourTermInterval FourTermInterval.Extrema FourTermInterval.Endpoint",
        "open Erdos142Interval90.CatalogueCNF Erdos142Interval90.AnchoredPrefix",
        "set_option maxRecDepth 65536", "set_option maxHeartbeats 0"]


def enumerate_masks(anchors):
    # A cross-check independent of the assignment file. Every added site must
    # avoid completing any original four-term row in any of its four roles.
    forbidden = [[] for _ in range(45)]
    for d in range(1, 15):
        for a in range(45-3*d):
            sites = [a+i*d for i in range(4)]
            row = sum(1 << i for i in sites)
            for i in sites:
                forbidden[i].append(row ^ (1 << i))
    result = {n: {} for n in range(20, 25)}
    for index, anchor in enumerate(anchors):
        def allowed(mask, i):
            return all(mask & row != row for row in forbidden[i])
        assert all(allowed(anchor, i) for i in range(45) if anchor >> i & 1)
        sites = [i for i in range(45) if not anchor >> i & 1 and allowed(anchor, i)]
        def visit(first, word):
            n = word.bit_count()
            if n >= 20:
                result[n].setdefault(word, index)
            if n == 24 or n + len(sites) - first < 20:
                return
            for j in range(first, len(sites)):
                i = sites[j]
                if allowed(word, i):
                    visit(j + 1, word | (1 << i))
        visit(0, anchor)
    return result


def main(build, prior, executable):
    stock, version, restore = configure(build, prior, executable)
    restore("WindowBound90")
    original = install(build, prior, stock)
    shutil.copyfile(HERE / "AnchoredSuffixBridge.lean", build / "AnchoredSuffixBridge.lean")
    stock.kernel(build, "AnchoredSuffixBridge")
    source = (HERE.parent / "affine/sparse22-sample.jsonl.gz").read_bytes()
    assert hashlib.sha256(source).hexdigest() == "171cdbb69c738b485cc44f884fbf7ccbdad345c30fad2c5955f1b4fdb5e15242"
    anchors = [json.loads(line)["anchor"] for line in gzip.decompress(source).splitlines()]
    assert len(anchors) == len(set(anchors)) == 33
    reference = json.loads((HERE / "sparse-cross-populations.json").read_bytes())
    raw = (HERE / "sparse-cross-assignments.tsv").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == reference["assignment_sha256"]
    expected = enumerate_masks(anchors)
    recovered = "".join(f"{n} {word} {index}\n" for n in sorted(expected)
                        for word, index in sorted(expected[n].items())).encode()
    assert recovered == raw
    for part in reference["parts"]:
        words = sorted(expected[part["population"]])
        assert len(words) == part["profiles"]
        assert hashlib.sha256(b"".join(struct.pack("<Q", m) for m in words)).hexdigest() == part["word_sha256"]

    def write(name, lines):
        (build / (name + ".lean")).write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
        stock.kernel(build, name)
    anchor_names = [f"SuffixAnchor{i:02}" for i in range(33)]
    for name in anchor_names:
        assert ORIGINAL_NAMESPACE + "." + name + ".suffix" in original["axioms"]
    base = "SparsePopulationBank"
    lines = ["import AnchoredSuffixBridge"] + ["import " + name for name in anchor_names]
    lines += ["", "namespace " + NAMESPACE, *OPEN, f"def anchors : List Nat := {anchors}",
              "theorem checkedAnchor (a : Nat) (listed : a ∈ anchors) {s : Nat → Bool}",
              "    (free : Free s 90) (includes : Contains s 45 a) : count s 45 45 ≤ 18 := by",
              "  simp only [anchors, List.mem_cons, List.not_mem_nil, or_false] at listed",
              "  rcases listed with " + " | ".join(["rfl"] * 33)]
    lines += [f"  · exact {ORIGINAL_NAMESPACE}.{name}.suffix free includes" for name in anchor_names]
    lines += ["", "def coversMask (word : Nat) : Bool := anchors.any fun a => decide (a &&& word = a)",
              "theorem suffix_of_cover {s : Nat → Bool} (free : Free s 90)",
              "    (covered : coversMask (mask s 0 45) = true) : count s 45 45 ≤ 18 := by",
              "  obtain ⟨a, listed, checked⟩ := List.any_eq_true.mp covered",
              "  exact checkedAnchor a listed free (contains_of_mask rfl (of_decide_eq_true checked))",
              "", "def accepted (population word : Nat) : Bool :=",
              "  coversMask word && decide (count word.testBit 0 45 = population)",
              "", "theorem total_of_cover (population : Nat) {s : Nat → Bool} (free : Free s 90)",
              "    (checked : accepted population (mask s 0 45) = true) : count s 0 90 ≤ population+18 := by",
              "  obtain ⟨covered, countOK⟩ := Bool.and_eq_true_iff.mp checked",
              "  have left := of_decide_eq_true countOK",
              "  have equiv : count (mask s 0 45).testBit 0 45 = count s 0 45 := by",
              "    apply count_agree", "    intro i _ hi",
              "    simpa only [Nat.zero_add] using mask_testBit s 0 45 i (by omega)",
              "  have right := suffix_of_cover free covered",
              "  have split : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45",
              "  omega", "", "end " + NAMESPACE]
    write(base, lines)
    declarations = [(base, NAMESPACE + "." + name) for name in ("checkedAnchor", "suffix_of_cover", "total_of_cover")]
    for n in (20, 21, 22, 23):
        words = sorted(expected[n])
        groups = []
        for at in range(0, len(words), 192):
            group = f"SparsePop{n}Part{at//192:02}"
            groups.append(group)
            lines = ["import " + base, "", f"namespace {NAMESPACE}.{group}", *OPEN,
                     f"def words : List Nat := {words[at:at+192]}",
                     f"theorem checked : words.all (accepted {n}) = true := by decide +kernel",
                     f"end {NAMESPACE}.{group}"]
            write(group, lines)
        name = f"SparsePop{n}Complete"
        def tree(names):
            if len(names) == 1:
                return names[0] + ".words"
            mid = len(names)//2
            return f"({tree(names[:mid])} ++ {tree(names[mid:])})"
        lines = ["import " + g for g in groups] + ["", f"namespace {NAMESPACE}.{name}", *OPEN,
                 f"def words : List Nat := {tree(groups)}",
                 f"theorem checked : words.all (accepted {n}) = true := by",
                 "  simp only [words, List.all_append, " + ", ".join(g+".checked" for g in groups) + "] <;> decide",
                 f"theorem size : words.length = {len(words)} := by decide +kernel",
                 "theorem upper {s : Nat → Bool} (free : Free s 90) (member : mask s 0 45 ∈ words) :",
                 f"    count s 0 90 ≤ {n+18} :=",
                 f"  total_of_cover {n} free (List.all_eq_true.mp checked _ member)",
                 f"end {NAMESPACE}.{name}"]
        # A singleton group has no append operation to simplify.
        if len(groups) == 1:
            lines[lines.index(next(l for l in lines if l.startswith("  simp only [words,")))] = (
                "  exact " + groups[0] + ".checked")
        write(name, lines)
        declarations += [(name, f"{NAMESPACE}.{name}." + k) for k in ("size", "upper")]
    report = {"source": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
              "compiler": version, "original": 47551705752, "coverage": reference["parts"],
              "new_population21_vs_original10015": reference["new_population21_vs_original10015"],
              "axioms": stock.audit(build, "AuditSparsePopulation", declarations), "exit_status": 0,
              "global_population21_complete": False}
    (build / "sparse-cross-verified.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report), flush=True)

if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
