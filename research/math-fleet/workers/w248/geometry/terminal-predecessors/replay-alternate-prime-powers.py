"""Cross-check each marked pair and replay its complete four-generator graph.

Run from this directory with the C++ executable's path as the sole argument.
The accompanying JSON Lines ledger records every pair and every signed sphere.
"""
import json
import pathlib
import subprocess
import sys


def product(a, b, n):
    return tuple(sum(a[2 * i + k] * b[2 * k + j] for k in range(2)) % n
                 for i in range(2) for j in range(2))


def validate(row, executable):
    n = row["n"]
    one = (1, 0, 0, 1)
    minus_one = (n - 1, 0, 0, n - 1)
    s = (0, n - 1, 1, 0)
    t = tuple(row["T"])
    assert (t[0] * t[3] - t[1] * t[2]) % n == 1
    assert (t[0] + t[3]) % n == row["trace"]
    st = product(s, t, n)
    assert product(product(st, st, n), st, n) == minus_one
    u = one
    for k in range(1, n + 1):
        u = product(u, t, n)
        if u == one:
            assert k == n == row["orderT"]
            break
    else:
        raise AssertionError("incorrect translation order")
    if executable:
        command = [executable, str(n), *map(str, t)]
        actual = json.loads(subprocess.check_output(command, text=True))
        assert all(row[key] == value for key, value in actual.items())
    assert row["full"] and sum(row["sphere"]) == row["order"]


if __name__ == "__main__":
    root = pathlib.Path(__file__).parent
    levels = {9: 3, 25: 5, 27: 3, 49: 7, 81: 3, 121: 11, 125: 5, 169: 13, 243: 3}
    rows = []
    for file in ['alternate-prime-power-metrics.jsonl', 'registered-prime-power-controls.jsonl']:
        rows.extend(json.loads(line) for line in (root / file).read_text().splitlines())
    executable = sys.argv[1] if len(sys.argv) == 2 else None
    for row in rows:
        validate(row, executable)
        assert row['c0'] == 0
        h = row['sphere']
        peak = max(range(len(h)), key=h.__getitem__)
        assert all(h[j] < h[j+1] for j in range(peak))
        assert all(h[j] > h[j+1] for j in range(peak, len(h)-1))
    for n, p in levels.items():
        traces = [row['trace'] for row in rows if row['n'] == n]
        candidates = [b for b in range(2, n, p) if p != 3 or b % 9 != 8]
        assert sorted(traces) == candidates
    assert set(levels) == {row['n'] for row in rows}
    print(len(rows), sum(row["order"] for row in rows),
          sum(row["blocked"] for row in rows), sum(row["c0"] for row in rows))
