"""Build the interval-gcd, Boolean-loop variant of PR 148823's finite certificate."""
from hashlib import sha256
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
FLEET = HERE.parents[1]
FILENAME = "oeis-a242879.R1.H1.lean"
BASE = FLEET / "a242-refactor-candidate" / "proofs" / FILENAME
ORIGINAL = FLEET / "a242879-check" / "proofs" / FILENAME
PREFIX = HERE.parent / "factorial-checker.lean"
BASE_HASH = "b8b9f5f662b4d1d7b26062b6cf62fc02776a04fc02da3ba5e9fea1ca506e7c80"
ORIGINAL_HASH = "02f40cccea7b3a9c4ba90966267c9e48437c5882356ae8c77550e65ca11901b7"
LEAF = re.compile(
    r"^(def (?:okc|tk)\d+_from\d+ : ∀ i < (\d+), (okIdx|okN) "
    r"\((\d+) \+ i\) = true :=) by decide \+kernel$",
    re.MULTILINE,
)
DATA_LINE = re.compile(r"^def (?:ch\d+|tc\d+|CHS|TCS|primeAt|entryAt) :?.*$", re.MULTILINE)


def digest(data):
    return sha256(data).hexdigest()


def checked_source(path, expected):
    contents = path.read_bytes()
    if digest(contents) != expected:
        raise ValueError(f"Unexpected input hash: {path}")
    return contents.decode("utf-8")


def generate():
    base = checked_source(BASE, BASE_HASH)
    original = checked_source(ORIGINAL, ORIGINAL_HASH)
    prefix = PREFIX.read_bytes()
    body = prefix.decode("utf-8").split("namespace A9F242879\n", 1)[1]
    body = body.rsplit("end A9F242879", 1)[0].strip()
    start = base.index("def pB (")
    end = base.index("lemma gap_sound ")
    credited = base[:start].replace(
        "-- Certificate data and mathematical argument from upstream PR #148823.",
        "-- Certificate data and mathematical argument from upstream PR #148823.\n"
        "-- The finite verification uses factorial gcd tests and Boolean loops over certificate blocks.",
    )
    candidate = credited + body + "\n\n" + base[end:]
    coverage = {"okIdx": [], "okN": []}

    def loop_proof(match):
        signature, width, predicate, offset = match.groups()
        start, size = int(offset), int(width)
        coverage[predicate].append((start, size))
        return (
            f"{signature} by\n"
            f"  apply (Nat.allLTTR_eq_true (n := {size}) "
            f"(f := fun i _ => {predicate} ({start} + i))).mp\n"
            "  decide +kernel"
        )

    candidate, count = LEAF.subn(loop_proof, candidate)
    assert count == 400
    for predicate, first, stop in [("okIdx", 0, 3000), ("okN", 4, 3001)]:
        leaves = coverage[predicate]
        assert len(leaves) == 200
        assert [i for start, size in leaves for i in range(start, start + size)] == list(range(first, stop))

    # Account for every source character after gap_sound. The inverse leaf transform
    # proves that no table, index, aggregate, consumer, or final theorem changed.
    def restore(match):
        return f"{match[1]} by decide +kernel"
    loop = re.compile(
        r"^(def (?:okc|tk)\d+_from\d+ : ∀ i < (\d+), (okIdx|okN) \((\d+) \+ i\) = true :=) by\n"
        r"  apply \(Nat\.allLTTR_eq_true \(n := \2\) \(f := fun i _ => \3 \(\4 \+ i\)\)\)\.mp\n"
        r"  decide \+kernel$",
        re.MULTILINE,
    )
    recovered, restored = loop.subn(restore, candidate[candidate.index("lemma gap_sound "):])
    assert restored == 400 and recovered == base[end:]
    assert candidate[candidate.index("open A9F242879 in"):] == original[original.index("open A9F242879 in"):]
    assert DATA_LINE.findall(candidate) == DATA_LINE.findall(original)
    data = "\n".join(DATA_LINE.findall(candidate)).encode("utf-8")
    assert len(DATA_LINE.findall(candidate)) == 45
    result = candidate.encode("utf-8")
    dest = HERE / "proofs" / FILENAME
    dest.parent.mkdir(exist_ok=True)
    dest.write_bytes(result)
    details = {
        "upstream_author": "joaonevess",
        "upstream_pr": 148823,
        "source_sha256": ORIGINAL_HASH,
        "split15_baseline_sha256": BASE_HASH,
        "factorial_prefix_sha256": digest(prefix),
        "generator_sha256": digest(Path(__file__).read_bytes()),
        "output_path": str(dest.relative_to(HERE)),
        "output_sha256": digest(result),
        "output_bytes": len(result),
        "preserved_data_and_index_lines": 45,
        "preserved_data_and_index_lines_sha256": digest(data),
        "leaf_count": 400,
        "okIdx_leaf_count": 200,
        "okIdx_index_range": [0, 2999],
        "okN_leaf_count": 200,
        "okN_index_range": [4, 3000],
        "aggregate_count": 40,
        "base_tail_restored_byte_for_byte_by_reversing_leaf_transform": True,
        "final_OMA_solution_byte_identical_to_upstream": True,
        "kernel_verification": "not performed by this generator",
    }
    (HERE / "manifest.json").write_text(json.dumps(details, indent=2) + "\n")


if __name__ == "__main__":
    generate()
