"""Replay the 310-core ordinary rank-13 cover and its exact pool-optimality certificate."""
import hashlib
import json
import subprocess
from pathlib import Path
from collections import defaultdict


def ordinary_words():
    return [w for w in range(1 << 23) if w != 2999143 and w.bit_count() == 13 and
            all(not(w & (w >> d) & (w >> (2*d)) & (w >> (3*d))) for d in range(1, 8))]


def simplify(rows):
    """Remove forced cores, implied requirements, and replaceable cores."""
    paid = 0
    while rows:
        if any(not options for options in rows.values()):
            break
        forced = {next(iter(options)) for options in rows.values() if len(options) == 1}
        if forced:
            paid += len(forced)
            rows = {w:s for w,s in rows.items() if not s & forced}
            continue
        requirements = {}
        for w,options in sorted(rows.items(), key=lambda pair:(len(pair[1]),pair[0])):
            if not any(stronger <= options for stronger in requirements.values()):
                requirements[w] = options
        column = defaultdict(set)
        for w,options in requirements.items():
            for m in options:
                column[m].add(w)
        keep = {}
        for m,covered in sorted(column.items(), key=lambda pair:(-len(pair[1]),pair[0])):
            if not any(covered <= replacement for replacement in keep.values()):
                keep[m] = covered
        retained = set(keep)
        rows = {w:options & retained for w,options in requirements.items()}
        if rows == requirements:
            break
    return paid, rows


def lower(node, rows, paid, target):
    forced, rows = simplify(rows)
    paid += forced
    if node.get("empty"):
        assert any(not s for s in rows.values())
        return 1, 1
    if node.get("fixed"):
        assert paid >= target
        return 1, 1
    if "weights" in node:
        # Every unchosen core pays at most cap units toward these positive integer demands.
        cap = node["cap"]
        assert type(cap) is int and cap > 0
        weights = dict(node["weights"])
        assert len(weights) == len(node["weights"])
        assert all(w in rows and type(n) is int and n > 0 for w,n in weights.items())
        columns = defaultdict(int)
        for w,options in rows.items():
            for m in options:
                columns[m] += weights.get(w, 0)
        assert all(n <= cap for n in columns.values())
        assert paid + (sum(weights.values()) + cap - 1) // cap >= target
        return 1, 1
    m = node["core"]
    assert any(m in s for s in rows.values())
    no = {w:s-{m} for w,s in rows.items()}
    yes = {w:s for w,s in rows.items() if m not in s}
    a,b = lower(node["yes"], yes, paid + 1, target)
    c,d = lower(node["no"], no, paid, target)
    return 1+a+c, b+d


def main():
    here = Path(__file__).resolve().parent
    data = json.loads((here/"certificate.json").read_bytes())
    all_cores = set(data["candidate_cores"])
    selected = set(data["selected_cores"])
    assert len(all_cores) == len(data["candidate_cores"]) == 957
    assert len(selected) == len(data["selected_cores"]) == 310 and selected <= all_cores
    words = ordinary_words()
    assert len(words) == data["ordinary_suffixes"] == 1185
    rows = {w:{m for m in all_cores if (w & m) == m} for w in words}
    assert all(s & selected for s in rows.values())
    assert all((2999143 & m) != m for m in selected)
    target = data["lower_bound"]["target"]
    assert target == len(selected)
    nodes, leaves = lower(data["lower_bound"]["decision"], rows, 0, target)
    assert (nodes, leaves) == (17, 9)
    print(f"{len(words)} ordinary words covered; exact minimum {target}/{len(all_cores)}; "
          f"arithmetic certificate {nodes} nodes / {leaves} leaves", flush=True)

    source = here.parents[3] / "portable-h1"/"reproduce.mjs"
    raw = source.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == data["original_h1_search_sha256"]
    prefix, marker, _ = raw.decode().partition("const expected=[3563,275020,")
    assert marker
    program = prefix + "\nconst cores = " + json.dumps(sorted(selected)) + ";\n" + """
const classify = certificateFree(twelveUpper(capacities12()), 3);
const result = incremental(cores.map(core => core * 2**22), 12, classify);
console.log(JSON.stringify(result));
"""
    raw_result = subprocess.check_output(["node","--input-type=module"], input=program, text=True)
    result = json.loads(raw_result)
    assert result == data["selected_numerical_replay"] and result["fails"] == 0
    print(f'{result["words"]} selected cores accepted in {result["nodes"]} numerical search calls')


if __name__ == "__main__":
    main()
