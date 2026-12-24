"""Generate balanced RupShardNN.lean files and Result.lean from all990-trees.jsonl."""
import argparse
import json
from pathlib import Path


def count_leaves(t):
    if isinstance(t, dict):
        return 1
    return count_leaves(t[1]) + count_leaves(t[2])


def emit_case(row):
    number, word = row["case"], row["word"]
    name = f"case{number:03}"
    lines = []

    def node(tree, tag, path):
        if isinstance(tree, dict):
            # Forward unit-propagation order = reversed resolution parents!
            steps = list(reversed(tree["parents"]))
            assert len(steps) > 0 and all(
                type(p) is int and 0 <= p < 9552 + len(path) for p in steps
            )
            data = "[" + ",".join(map(str, steps)) + "]"
            lines.append(f"private def {name}_{tag} : Tree := .leaf {data}")
            method = f"by\n  unfold {name}_{tag} Tree.Valid\n  decide +kernel"
        else:
            pivot, yes, no = tree
            assert type(pivot) is int and pivot > 0
            yl = node(yes, tag + "Y", path + [(pivot, True)])
            nl = node(no, tag + "N", path + [(pivot, False)])
            lines.append(f"private def {name}_{tag} : Tree := .split {pivot} {yl} {nl}")
            method = f"⟨{yl}_valid, {nl}_valid⟩"
        p = "[" + ",".join(f"({k},{str(b).lower()})" for k, b in path) + "]"
        nm = f"{name}_{tag}"
        lines.append(f"private theorem {nm}_valid : {nm}.Valid {word} {p} := {method}")
        return nm

    root = node(row["tree"], "root", [])
    lines.extend(
        [
            f"theorem excludes_{name} (v : Nat → Bool)",
            "    (base : ∀ i, i < 9538 → PackedHolds v (packedRow i))",
            f"    (bits : ∀ j, j < 14 → v (unitIndex j) = ({word} : Nat).testBit j) : False :=",
            f"  refute {word} {root} {root}_valid v base bits",
        ]
    )
    return "\n".join(lines)


def shard_partition(rows, n_shards):
    buckets = [[] for _ in range(n_shards)]
    totals = [0] * n_shards
    weighted = sorted(
        ((count_leaves(r["tree"]), r["case"], r) for r in rows),
        key=lambda x: (-x[0], x[1]),
    )
    for w, idx, r in weighted:
        b = min(range(n_shards), key=lambda k: (totals[k], k))
        buckets[b].append(r)
        totals[b] += w
    for b in buckets:
        b.sort(key=lambda r: r["case"])
    return buckets, totals


def main():
    ps = argparse.ArgumentParser()
    ps.add_argument("trees", type=Path)
    ps.add_argument("outdir", type=Path)
    ps.add_argument("--shards", type=int, default=20)
    ps.add_argument("--only-shard", type=int, default=-1)
    ps.add_argument("--emit-result", action="store_true")
    args = ps.parse_args()
    args.outdir.mkdir(parents=True, exist_ok=True)

    rows = [json.loads(line) for line in args.trees.read_text().splitlines() if line.strip()]
    assert len(rows) == 990
    buckets, totals = shard_partition(rows, args.shards)

    targets = [args.only_shard] if args.only_shard >= 0 else list(range(args.shards))
    for s in targets:
        cases = buckets[s]
        header = [
            "import E107Direct.RupTree",
            "",
            f"/-! Balanced RUP decision-tree shard {s:02d} ({len(cases)} cases, {totals[s]} leaves). -/",
            "",
            "namespace E107.RupTree",
            "open E107.PackedUnitCases",
            "set_option maxRecDepth 65536",
            "set_option maxHeartbeats 0",
            "",
            "\n\n".join(emit_case(r) for r in cases),
            "",
            "end E107.RupTree",
            "",
        ]
        (args.outdir / f"RupShard{s:02d}.lean").write_text("\n".join(header))
        print(f"Wrote RupShard{s:02d}.lean: {len(cases)} cases, {totals[s]} leaves")

    if args.emit_result:
        owner = {}
        for s, cases in enumerate(buckets):
            for r in cases:
                owner[r["case"]] = s
        assert set(owner.keys()) == set(range(990))
        imps = [f"import E107Direct.RupShard{s:02d}" for s in range(args.shards)]
        imps.append("import E107Direct.BridgeBase")
        lines = imps + [
            "",
            "/-! Complete 990-case Erdős 107 H2 refutation assembled from all 20 balanced RUP shards. -/",
            "",
            "namespace E107.RupTree",
            "open E107.PackedUnitCases",
            "",
        ]
        for k in range(20):
            lo, hi = k * 50, min((k + 1) * 50, 990)
            lines.append(f"private theorem range_{k:02d} (i : Nat) (hlo : {lo} ≤ i) (hhi : i < {hi})")
            lines.append("    (v : Nat → Bool)")
            lines.append("    (base : ∀ r, r < 9538 → PackedHolds v (packedRow r))")
            lines.append("    (bits : ∀ j, j < 14 → v (unitIndex j) = (validWords[i]?.getD 0).testBit j) : False := by")
            lines.append("  have hcases : " + " ∨ ".join(f"i = {x}" for x in range(lo, hi)) + " := by omega")
            lines.append("  rcases hcases with " + " | ".join(["h"] * (hi - lo)))
            for x in range(lo, hi):
                s = owner[x]
                row = next(r for r in buckets[s] if r["case"] == x)
                lines.append(f"  · subst h; exact excludes_case{x:03} v base (by simpa [show validWords[{x}]?.getD 0 = {row['word']} by decide] using bits)")
            lines.append("")
        lines.append("theorem all_words_excluded (i : Fin 990) (v : Nat → Bool)")
        lines.append("    (base : ∀ r, r < 9538 → PackedHolds v (packedRow r))")
        lines.append("    (bits : ∀ j, j < 14 → v (unitIndex j) = (validWords[i.val]?.getD 0).testBit j) : False := by")
        for k in range(19):
            lo, hi = k * 50, (k + 1) * 50
            lines.append(f"  by_cases h{k:02d} : i.val < {hi}")
            lines.append(f"  · exact range_{k:02d} i.val (by omega) h{k:02d} v base bits")
        lines.append("  exact range_19 i.val (by omega) i.isLt v base bits")
        lines.append("")
        lines.append("end E107.RupTree")
        lines.append("")
        lines.append("/-- Complete kernel-verified proof of the registered Erdős 107 H2 obligation. -/")
        lines.append("theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=")
        lines.append("  OMA.E107CompactProof.target_from_direct E107.RupTree.all_words_excluded")
        lines.append("")
        (args.outdir / "Result.lean").write_text("\n".join(lines))
        print("Wrote Result.lean")


if __name__ == "__main__":
    main()
