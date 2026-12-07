"""Replay both components of the exceptional singleton signatures with exact integers."""

from pathlib import Path
import json
import re


MODULUS = 1_000_003
ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "certificates/eleven-core/exceptional-lean/ExceptionalSignatureData.lean"


def original_hue(word, n, i, j):
    lo, hi = sorted((i, j))
    position = lo * (2 * n - lo - 1) // 2 + hi - lo - 1
    return (word >> (3 * position)) & 7


def spoke(code, middle, site):
    position = site if site < middle else site - 1
    return (code >> (2 * position)) & 3


def score_tail(colors, marks):
    result = 0
    for i, u in enumerate(marks):
        for j, v in enumerate(marks):
            if i != j:
                value = (u + v + 1) ** 2 + (colors(i, j) + 1) * (u * v + 1)
                result += (value % MODULUS) ** 3
    return result % MODULUS


def check(root_id, word, source):
    n = 6 if root_id < 5471 else 7
    literal = re.search(rf"def scores{n} : List Nat := \[([^\]]+)\]", source)
    scores = {int(s) for s in literal[1].split(",")}
    heads = {score // MODULUS for score in scores}
    row_table = source.split(f"def accepted{root_id} : Nat → List Nat", 1)[1].split("| _", 1)[0]
    expected = {
        (int(site), int(code))
        for site, codes in re.findall(r"\| (\d+) => \[([^\]]*)\]", row_table)
        for code in codes.split(",") if code
    }
    base = [sum(8 ** original_hue(word, n, i, j) for j in range(n) if i != j) for i in range(n)]
    survivors = []
    confirmed = []
    for middle in range(n):
        old_terms = [0 if i == middle else 8 ** original_hue(word, n, i, middle) for i in range(n)]
        for code in range(4 ** (n - 1)):
            new_terms = [0 if i == middle else 8 ** spoke(code, middle, i) for i in range(n)]
            marks = [sum(new_terms) if i == middle else base[i] - old_terms[i] + new_terms[i] for i in range(n)]
            head = sum(mark ** 3 for mark in marks) % MODULUS
            if head not in heads:
                continue
            survivors.append([middle, code])

            def colors(i, j):
                if i == middle or j == middle:
                    return spoke(code, middle, j if i == middle else i)
                return original_hue(word, n, i, j)

            if head * MODULUS + score_tail(colors, marks) in scores:
                confirmed.append([middle, code])
    assert {tuple(pair) for pair in confirmed} == expected
    return dict(root=root_id, words=n * 4 ** (n - 1), survivors=survivors, complete_score_matches=confirmed)


def main():
    source = DATA.read_text()
    cases = re.findall(r"def word(\d+) : Nat := (\d+)", source)
    rows = [check(int(root_id), int(word), source) for root_id, word in cases]
    words = sum(row["words"] for row in rows)
    surviving = sum(len(row["survivors"]) for row in rows)
    matches = sum(len(row["complete_score_matches"]) for row in rows)
    assert (len(rows), words, surviving, matches) == (13, 124928, 195, 126)
    print(json.dumps(dict(words=words, full_scores_required=surviving, roots=rows, complete_score_matches=matches), indent=2))


if __name__ == "__main__":
    main()
