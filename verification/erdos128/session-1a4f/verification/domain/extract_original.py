"""Reproduce/audit exact original declaration blocks, adapting imports only.

The extracted closure occupies the original namespaces. Integration must use
this closure or the full originals consistently; importing both duplicates
declarations. No source definition or theorem statement is substituted.
"""
import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
OUT = REPO / "lemmas/E128Session1a4f/Original"
REF = "cab699ae1168696a0bef6ff3be234429737df6b2"
SOURCES = {
    "W160Mask": "54174baa96d7350e1211bd735a4ec250c4d03a22",
    "Interpolation": "b3b981a118fb65174c65bd515a10f77531fbcdef",
    "VegaDonors": "09eecfbe966f786dd49c29057168c73f3664c122",
}


def between(source, start, stop):
    a = source.index(start)
    b = source.index(stop, a)
    return source[a:b]


def line(source, start):
    a = source.index(start)
    return source[a:source.index("\n", a) + 1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    sources = {}
    for name, expected in SOURCES.items():
        raw = (HERE / "inputs" / (name + ".lean")).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        assert blob == expected, (name, "immutable source blob mismatch")
        sources[name] = raw.decode()
    blocks = {
        "W160Mask": [between(sources["W160Mask"], "namespace W160VegaRounding\n",
                              "\n\nset_option maxRecDepth 10000 in\nprivate theorem adjSymm")],
        "Interpolation": [between(sources["Interpolation"], "namespace W160Interpolation\n",
                                   "\ntheorem mix_sum")],
        "VegaDonors": [
            between(sources["VegaDonors"], "namespace W9061604VegaDonors\n", "private def masks"),
            line(sources["VegaDonors"], "private def heavyMasks"),
            line(sources["VegaDonors"], "private def occupiedMasks"),
            between(sources["VegaDonors"], "def selected (", "def image ("),
            between(sources["VegaDonors"], "def Heavy (", "abbrev DonorSparse"),
        ],
    }
    imports = {
        "W160Mask": "import Mathlib.Data.Fintype.Basic\n",
        "Interpolation": "import Mathlib.Data.Real.Basic\nimport Mathlib.Algebra.BigOperators.Ring.Finset\n",
        "VegaDonors": "import E128Session1a4f.Original.W160Mask\nimport E128Session1a4f.Original.Interpolation\n",
    }
    namespaces = {"W160Mask": "W160VegaRounding", "Interpolation": "W160Interpolation",
                  "VegaDonors": "W9061604VegaDonors"}
    OUT.mkdir(parents=True, exist_ok=True)
    bindings = []
    for name, chunks in blocks.items():
        text = imports[name] + "\n/- Exact original declaration blocks, extracted by sess-20261214-0603-1a4f.\n" + \
            "Source: " + REF + "; W9061604/W160/W17.\n" + \
            "Use this closure or the original full closure consistently, never both. -/\n" + \
            "\n".join(chunks) + "\nend " + namespaces[name] + "\n"
        path = OUT / (name + ".lean")
        if args.check:
            assert path.read_text() == text, (name, "copied declaration body changed")
        else:
            path.write_text(text)
        bindings.append({"module": "E128Session1a4f.Original." + name,
                         "original_git_blob": SOURCES[name],
                         "copied_block_sha256": [hashlib.sha256(c.encode()).hexdigest() for c in chunks],
                         "owned_sha256": hashlib.sha256(text.encode()).hexdigest()})
    report = {"source_commit": REF, "status": "exact_original_declaration_blocks_match",
              "scope": "Original definitions only; no replacement source statements or assumptions",
              "namespace_note": "Use extracted closure or original full closure consistently, never both",
              "bindings": bindings}
    if not args.check:
        (HERE / "extraction-binding.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
