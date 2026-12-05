"""Verify each closing word in the full integral lift and its length and trace."""
import json
import sys
from pathlib import Path


def evaluate(word):
    a, b, c, d = 1, 0, 0, 1
    for letter in word:
        if letter == "s":
            a, b, c, d = b, -a, d, -c
        elif letter == "S":
            a, b, c, d = -b, a, -d, c
        elif letter == "t":
            b, d = b + a, d + c
        elif letter == "T":
            b, d = b - a, d - c
        else:
            raise ValueError(letter)
    assert a * d - b * c == 1
    return a, b, c, d


def certify(row):
    n, radius, length, word = (row[k] for k in ("n", "depth", "odd_girth", "word"))
    assert n % 2 == 1 and length % 2 == 1 and length == 2 * radius + 1 == len(word)
    assert len(row["projective_spheres"]) == radius + 1
    a, b, c, d = evaluate(word)
    assert b % n == c % n == 0 and a % n == d % n and a % n in (1, n - 1)
    if a % n == n - 1:
        i = next(i for i, letter in enumerate(word) if letter in "sS")
        word = word[:i] + word[i].swapcase() + word[i + 1:]
        a, b, c, d = evaluate(word)
    assert (a % n, b % n, c % n, d % n) == (1, 0, 0, 1)
    trace = a + d
    assert trace % 2 == 0 and (trace - 2) % (2 * n * n) == 0
    if trace == 2:
        assert length >= n
    else:
        assert abs(trace) >= 2 * n * n - 2
    return {"n": n, "first_horizontal_radius": radius, "odd_girth": length,
            "full_closing_word": word, "integer_lift": [a,b,c,d],
            "trace_multiplier": (trace - 2) // (2 * n * n),
            "projective_spheres": row["projective_spheres"]}


if __name__ == "__main__":
    rows = [certify(json.loads(line)) for line in Path(sys.argv[1]).read_text().splitlines()]
    assert [r["n"] for r in rows] == list(range(3, 502, 2))
    Path(sys.argv[2]).write_text("".join(json.dumps(r, separators=(",",":"))+"\n" for r in rows))
    print(json.dumps({"rows": len(rows), "parabolic": sum(r["trace_multiplier"]==0 for r in rows),
                      "absolute_trace_multiplier_one": sum(abs(r["trace_multiplier"])==1 for r in rows),
                      "mixed_first": next(r["n"] for r in rows if r["odd_girth"]<r["n"])}))
