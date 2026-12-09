"""Generate the hereditary specialization of the pinned Erdős 99 row bound.

From a checkout containing the pinned FP19 tree:
    python w57_localize_rows.py --prior prior --output W57LocalizedRows.lean

Compile canonical SkeletonChain modules in this order:
    Interface ContactMinimal StrictStress SkeletonRelease SkeletonEHyp
    SkeletonSecondOrderA SkeletonSecondOrderB SkeletonGlue PointwiseStress SkeletonMain
Then compile W57Active, then W57LocalizedRows, and replay W57LocalizedRows with leanchecker.
"""

import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re
import subprocess

PIN = "6ac62e9246e8433fd5cec887b956282201c992be"
# Each row identifies its source line extent, declaration, and the expected
# total number of executable occurrences of its name in the entire closure.
MODULES = {
    "ContactMinimal": (
        "6e2ef9897f3f8520595e33ef4b71f093d96f1948", "E99.ContactMinimal",
        "",
        [
            (517, 530, "perturbation_strong", 4),
            (535, 539, "perturbation", 3),
            (564, 600, "exists_crossing_unit_pair", 2),
            (605, 634, "unit_neighbours_not_in_half_plane", 2),
        ],
    ),
    "StrictStress": (
        "b62c08d9841d85c19ead84fbc15a718253c11a3f", "E99.StrictStress",
        "E99.ContactMinimal",
        [
            (779, 807, "exists_diam_pair_of_unit_closed", 3),
            (947, 989, "exists_unit_neighbour_of_diam_pair", 3),
        ],
    ),
    "SkeletonEHyp": (
        "3eb05da9debe9755b1c5d7035e217db7dc18cdaf", "E99.Skeleton",
        "E99.ContactMinimal E99.StrictStress",
        [
            (179, 183, "mem_skeleton_of_dist_eq_diam", 9),
            (204, 212, "diam_skeleton", 4),
            (256, 258, "ehyp_diam_skeleton", 4),
            (273, 282, "diamPairs_edges_skeleton", 2),
            (353, 358, "skeleton_fan_of_not_diam", 3),
            (363, 373, "skeleton_boundary", 2),
            (376, 386, "mem_hullVertices_skeleton_of_dist_eq_diam", 2),
            (389, 401, "mem_hullVertices_skeleton_iff", 7),
            (432, 488, "skeleton_not_collinear", 2),
            (611, 632, "locking", 3),
            (1141, 1238, "skeleton_connected", 2),
            (1948, 1999, "stressForm_self_eq_zero", 2),
            (2022, 2106, "stressForm_flex_eq_zero", 2),
            (2164, 2309, "skeleton_rowCount_of_stress_aux", 2),
        ],
    ),
    "SkeletonGlue": (
        "01d8b0ff90858c1f3f9108fe970f4060e0783c8c", "E99.SkeletonGlue",
        "E99.ContactMinimal E99.Skeleton",
        [
            (83, 84, "separated", 3),
            (87, 89, "not_collinear", 3),
            (92, 93, "stressSign", 2),
            (96, 98, "secondOrderExtension", 3),
            (103, 109, "skeleton_rowCount_of_unitPositiveStress", 2),
            (114, 119, "skeleton_rowCount_of_pointwiseStress", 2),
        ],
    ),
    "PointwiseStress": (
        "ccf5b40363b79f3ad71b2b2ba44b10a30b27bb43", "E99.PointwiseStress",
        "E99.ContactMinimal E99.StrictStress E99.Skeleton",
        [
            (119, 195, "isFlex_of_admissible", 2),
            (312, 394, "hasPointwiseStress", 2),
        ],
    ),
    "SkeletonMain": (
        "dd30c8c6a888bf336b8105efb1f2a9025f75a9b0", "E99.SkeletonMain",
        "E99.ContactMinimal E99.Skeleton",
        [
            (66, 68, "hasPointwiseStress_of_isContactMinimal", 2),
            (73, 77, "skeleton_rowCount", 1),
        ],
    ),
}

HEADER = """/-
SPDX-License-Identifier: Apache-2.0
Mechanically specialized from factory-ahmet-demirbas/erdos99-reduction at
6ac62e9246e8433fd5cec887b956282201c992be. Original proofs are by the Erdős 99
workstream, experiments E-12, E-19, E-27 and E-39 (Factory Droid). These
proofs use the work of Naveen Stewart, Erdos-99-Partial, commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d. See the original SPDX license
and the source repository's LICENSE and NOTICE for full attribution.
https://github.com/factory-ahmet-demirbas/erdos99-reduction
https://github.com/Naveen18888/Erdos-99-Partial
Changes: select only the row-count dependency chain, replace global
contact-minimality with W57.Active.IsMinimal, route its preservation lemma
to the hereditary version, and give the resulting declarations fresh names.
All unchanged declarations are imported from their original modules.
-/
import SkeletonChain.SkeletonMain
import W57Active
"""

FOOTER = """
namespace W57.LocalRows

open Set Metric EuclideanGeometry
open E99.ContactMinimal E99.Skeleton

/-- Every triangle-free global optimizer admits an active-set-dominated
optimizer on which the skeleton row inequality holds. -/
theorem exists_dominated_row_count {n : ℕ} {A : Finset ℝ²}
    (hA : TriangleFreeMinimizer n A) (hn : 3 ≤ n) :
    ∃ B : Finset ℝ², W57.Active.Dominates A B ∧ W57.Active.IsMinimal n B ∧
      2 * (skeleton B).card ≤
        (Erdos99.unitEdges (skeleton B)).card + (Erdos99.diamPairs (skeleton B)).card + 2 := by
  obtain ⟨B, hAB, hB⟩ := W57.Active.exists_minimal hA
  exact ⟨B, hAB, hB, E99.SkeletonMain.skeleton_rowCount_w57Active hB hn⟩

#print axioms E99.SkeletonMain.skeleton_rowCount_w57Active
#print axioms exists_dominated_row_count
end W57.LocalRows
"""


def pinned_file(prior, module, expected):
    path = f"SRC/SkeletonChain/{module}.lean"
    source = prior / path
    if source.is_file():
        data = source.read_bytes()
    else:
        data = subprocess.check_output(["git", "-C", str(prior), "show", f"{PIN}:{path}"])
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if blob != expected:
        raise ValueError(f"{path}: expected git blob {expected}, got {blob}")
    return data.decode().splitlines(keepends=True)


def generate(prior):
    expected = {name: count for _, _, _, rows in MODULES.values() for _, _, name, count in rows}
    expected["IsContactMinimal"] = 31
    replacements = {name: name + "_w57Active" for name in expected}
    replacements["IsContactMinimal"] = "W57.Active.IsMinimal"
    words = re.compile(r"(?<![\w'])(" + "|".join(map(re.escape, replacements)) + r")(?![\w'])")
    counts = Counter()
    result = [HEADER]

    def substitute(match):
        counts[match[0]] += 1
        return replacements[match[0]]

    for module, (blob, namespace, opens, rows) in MODULES.items():
        lines = pinned_file(prior, module, blob)
        result.extend(["", f"namespace {namespace}", "", "open Set Metric EuclideanGeometry Filter",
                       "open scoped InnerProductSpace Topology"])
        if opens:
            result.append("open " + opens)
        for start, end, name, _ in rows:
            excerpt = lines[start - 1:end]
            if not re.match(r"(?:theorem|lemma) " + re.escape(name) + r"\b", excerpt[0]):
                raise ValueError(f"incorrect declaration at {module}:{start}: {name}")
            result.extend(["", f"-- SRC/SkeletonChain/{module}.lean, lines {start}–{end}."])
            edited = []
            for line in excerpt:
                code, marker, comment = line.partition("--")
                if re.search(r"/-|-/", code):
                    raise ValueError(f"unhandled block comment in {module}:{start} {name}")
                if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", code):
                    raise ValueError(f"unapproved token in {module}:{start} {name}")
                edited.append(words.sub(substitute, code) + marker + comment)
            result.append("".join(edited).rstrip())
        result.extend(["", f"end {namespace}"])
    if counts != expected:
        raise ValueError(f"unexpected substitutions: got {dict(counts)}; expected {expected}")
    result.append(FOOTER)
    return "\n".join(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prior", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--check", action="store_true", help="compare to an existing output")
    args = parser.parse_args()
    data = generate(args.prior).encode()
    if args.check:
        if args.output.read_bytes() != data:
            raise SystemExit(f"generated file mismatch: {args.output}")
    else:
        args.output.write_bytes(data)
    print(f"{hashlib.sha256(data).hexdigest()}  {args.output}")


if __name__ == "__main__":
    main()
