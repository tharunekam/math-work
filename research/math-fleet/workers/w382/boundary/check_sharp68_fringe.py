"""Check the exact 23-site fringe for all 2,894 high-density physical 45-site words."""
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent / "census"
sys.path.insert(0, str(CENSUS))
from native_project import configure
from forward_tables import lookup

SPACE = "Erdos142Interval90.FringeCover.Width68"
PAGE = 24


def certificate(case, population):
    word = case["word"]
    fixed = word << 23
    allowed = case["available"]
    bound = case["maximum"]
    witness = fixed | case["one_maximizer"]
    assert word < 1 << 45 and word.bit_count() == population
    assert case["one_maximizer"] < 1 << 23 and case["one_maximizer"].bit_count() == bound
    assert all(not (witness & (witness >> d) & (witness >> (2*d)) & (witness >> (3*d)))
               for d in range(1, 30))
    reason = []
    for i in range(23):
        if allowed >> i & 1:
            reason.append("0")
        else:
            d = next(d for d in range(1, 30) if i+3*d < 68 and
                     all((fixed >> (i+t*d)) & 1 for t in (1, 2, 3)))
            reason.append(str(d))

    @lru_cache(None)
    def cover(v):
        if v.bit_count() <= bound:
            return ".leaf"
        a, d, _ = next(row for row in case["rows"] if row[2] & v == row[2])
        children = []
        for t in range(4):
            p = a+t*d
            if p < 23:
                assert v >> p & 1
                children.append(cover(v ^ (1 << p)))
            else:
                assert fixed >> p & 1
                children.append(".leaf")
        return "(.row " + " ".join([str(a), str(d)] + children) + ")"

    return (f"⟨⟨{word}, {allowed}, (fun j => {lookup('j',reason)}), {cover(allowed)}⟩, "
            f"{bound}, {witness}⟩")


def run(build, prior, exe):
    stock, version, restore = configure(build, prior, exe)
    roots = [HERE, CENSUS] + [HERE.parent / d for d in ("lean", "forest", "unit", "extrema", "affine", "joins", "halves")]
    copied = set()

    def copy(name):
        if name == "Std" or name in stock.BASE or name in copied:
            return
        copied.add(name)
        src = next(root / (name+".lean") for root in roots if (root / (name+".lean")).is_file())
        shutil.copyfile(src, build / (name+".lean"))
        for child in stock.imports(src):
            copy(child)

    copy("FringeCover")
    restore("FringeCover")

    def kernel(name, deps, lines):
        body = ["import " + dep for dep in deps] + ["", "namespace " + SPACE,
                "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.FringeCover",
                "set_option maxHeartbeats 0", "set_option maxRecDepth 131072", ""] + lines + ["", "end " + SPACE, ""]
        (build / (name+".lean")).write_text("\n".join(body), encoding="utf-8", newline="\n")
        stock.kernel(build, name)
        return name

    source = json.loads((HERE.parent / "sharp68/extreme-45-fringes.json").read_bytes())
    results = []
    witness33 = sum(1 << (i-1) for i in [1,2,3,6,7,9,10,15,16,17,19,20,22,26,31,32,34,35,39,40,41,
                                            50,52,53,55,56,57,61,63,64,66,67,68])
    for population, top, size in [(23, 9, 2892), (24, 6, 2)]:
        cases = source[str(population)]["cases"]
        assert len(cases) == len({c["word"] for c in cases}) == size
        assert max(c["maximum"] for c in cases) == top

        def page(first):
            part = cases[first:first+PAGE]
            stem = f"high{population}Page{first//PAGE}"
            lines = [f"def {stem} : List Extremum := [" + ",\n".join(certificate(c,population) for c in part) + "]",
                     f"theorem {stem}OK : {stem}.all (Extremum.check {top}) = true := by decide +kernel"]
            return stem, kernel(f"Sharp68R{population}Page{first//PAGE}", ["FringeCover"], lines)

        with ThreadPoolExecutor(max_workers=2) as pool:
            pairs = list(pool.map(page, range(0, size, PAGE)))

        def join(names):
            if len(names) == 1:
                return names[0]
            middle = len(names)//2
            return "(" + join(names[:middle]) + " ++ " + join(names[middle:]) + ")"

        labels, deps = map(list, zip(*pairs))
        root = f"high{population}"
        lines = [f"def {root} : List Extremum := " + join(labels),
                 f"theorem {root}Checked : {root}.all (Extremum.check {top}) = true := by",
                 f"  unfold {root}"]
        if len(labels) > 1:
            lines += ["  simp only [List.all_append, " + ", ".join(s+"OK" for s in labels) + ", Bool.and_self]"]
        else:
            lines += ["  exact " + labels[0] + "OK"]
        lines += [f"theorem {root}Bound {{s : Nat → Bool}} (free : Free s 90)",
                  f"    (mem : mask s 23 45 ∈ {root}.map (fun r => r.input.word)) : count s 0 23 ≤ {top} := by",
                  "  obtain ⟨r, member, word⟩ := List.mem_map.mp mem",
                  f"  obtain ⟨cap, upper, _⟩ := exact_for {root}Checked member",
                  "  exact Nat.le_trans (upper s free word.symm) cap"]
        audits = [root+"Checked", root+"Bound"]
        if population == 23:
            lines += [f"theorem lower33 : ∃ s : Nat → Bool, Free s 68 ∧ count s 0 68 = 33 :=",
                      f"  ⟨Nat.testBit {witness33}, Erdos142Interval90.PackedFree.sound 68 {witness33} (by decide +kernel), by decide +kernel⟩"]
            audits.append("lower33")
        main = kernel(f"Sharp68R{population}Complete", deps, lines)
        ax = stock.audit(build, f"Sharp68R{population}Audit", [(main, SPACE + "." + n) for n in audits])
        results.append(dict(high_population=population, physical_words=size, maximum=top, axioms=ax))
    receipt = dict(commit=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"], compiler=version,
                   results=results, exit_status=0)
    (build/"sharp68-fringe.receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt), flush=True)


if __name__ == "__main__":
    run(*(Path(p).resolve() for p in sys.argv[1:4]))
