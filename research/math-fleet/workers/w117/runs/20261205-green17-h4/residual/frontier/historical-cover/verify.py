"""Check the exhaustive prefix tree inherited from W02 and bind the 488 frozen cases to it."""
import gzip
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parent
residual = root.parents[1]


def read_json(name):
    return json.loads((root / name).read_bytes())


def read_source():
    raw = gzip.decompress((residual / "frontier/w02-frontier.json.gz").read_bytes())
    assert hashlib.sha256(raw).hexdigest() == "3f15604b434f2ebb3e668e20292d4850ea36c57a13d99a1498794e77bd17741a"
    state = json.loads(raw)
    return {
        "externally_reported_28": state["initial_externally_exhausted"],
        "externally_reported_1098": [row["cube"] for row in state["complete_subcube_runs"]],
        "historical_pending_53": state["pending"],
    }


def find_omitted_branches(groups):
    trie = {}
    terminal = "end"
    for group in groups.values():
        for cube in group:
            assert len(cube) == len({abs(lit) for lit in cube})
            node = trie
            for lit in cube:
                assert terminal not in node
                node = node.setdefault(lit, {})
            assert not node
            node[terminal] = True
    omitted = []
    stack = [(trie, [])]
    binary = 0
    while stack:
        node, path = stack.pop()
        if terminal in node:
            assert len(node) == 1
            continue
        children = list(node)
        if len(children) == 1:
            omitted.append(path + [-children[0]])
        else:
            assert len(children) == 2 and children[0] == -children[1]
            binary += 1
        for lit in children:
            stack.append((node[lit], path + [lit]))
    return omitted, binary


def check_step(db, conclusion, hints):
    assignment = {-lit for lit in conclusion}
    assert len(assignment) == len(conclusion)
    assert all(-v not in assignment for v in assignment)
    for index, hint in enumerate(hints):
        assert isinstance(hint, int) and 1 <= hint <= len(db)
        reason = db[hint - 1]
        assert not any(lit in assignment for lit in reason)
        free = [lit for lit in reason if -lit not in assignment]
        if not free:
            assert index + 1 == len(hints)
            return
        assert len(free) == 1
        assignment.add(free[0])
    raise ValueError("no conflict in the supplied original RUP hints")


def lean_guard_set():
    """Read the constructors of the checked concrete Lean value, including its private subtrees."""
    import re
    source = (root / "HistoricalCover.lean").read_text()
    definitions = re.findall(r"(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)", source)
    trees = {}
    for name, term in definitions:
        tokens = re.findall(r"\(|\)|\.split|\.leaf|part\d+|\d+", term)
        if "".join(tokens) != "".join(term.split()):
            raise ValueError("unaccounted syntax in concrete tree")
        it = iter(tokens)
        def parse():
            token = next(it)
            if token == ".leaf":
                return None
            if token in trees:
                return trees[token]
            assert token == "(" and next(it) == ".split"
            v = int(next(it)) + 1
            assert 1 <= v <= 278
            yes, no = parse(), parse()
            assert next(it) == ")"
            return (v, yes, no)
        trees[name] = parse()
        assert next(it, None) is None
    guards = []
    stack = [(trees["historicalTree"], ())]
    while stack:
        node, path = stack.pop()
        if node is None:
            guards.append(path)
            continue
        var, yes, no = node
        stack.extend([(yes, path + (var,)), (no, path + (-var,))])
    return sorted(guards)


def main():
    raw = (residual / "inputs/formula.cnf").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
    cnf = [tuple(map(int, line.split()[:-1])) for line in raw.splitlines()[1:]]
    assert len(cnf) == 21602
    groups = read_source()
    missing, binary = find_omitted_branches(groups)
    verified = read_json("original-clause-exclusions.json")
    remaining = read_json("remaining-siblings.json")
    expected = sorted(map(tuple, missing))
    assert len(expected) == len(set(expected)) == 1012 and binary == 1178
    covered = [r["guard"] for r in verified] + remaining
    assert sorted(map(tuple, covered)) == expected
    assert len(verified) == 432 and len(remaining) == 580
    for row in verified:
        assert set(row["clause"]) <= {-v for v in row["guard"]}
        assert len(row["steps"]) == 1
        conclusion, hints = row["steps"][0]
        assert conclusion == row["clause"]
        check_step(cnf, conclusion, hints)
    groups["direct_432"] = [r["guard"] for r in verified]
    groups["gaps_580"] = remaining
    by_guard = {}
    for k, guards in groups.items():
        for i, guard in enumerate(guards):
            key = tuple(sorted(guard))
            assert key not in by_guard
            by_guard[key] = (k, i)
    assert len(by_guard) == 2191
    all_signed = sorted(tuple(g) for guards in groups.values() for g in guards)
    assert lean_guard_set() == all_signed
    ledger = (residual / "inputs/ledger.json").read_bytes()
    assert hashlib.sha256(ledger).hexdigest() == "10ebcdee9fed98a05c4b9d8b3466a55931128a04b5b65756b536ff330d864c19"
    observed = {k: [] for k in groups}
    frozen = json.loads(ledger)
    for i, row in enumerate(frozen):
        k, j = by_guard[tuple(sorted(row["cube"]))]
        observed[k].append([i, j])
    cross = read_json("frozen-crosswalk.json")
    assert observed == cross["exact"] and not cross["other"]
    print(f"{len(by_guard)} disjoint terminal guards in an exhaustive Boolean partition")
    print(f"{len(verified)} independently certified original-clause exclusions")
    print(f"{len(set(tuple(sorted(r['clause'])) for r in verified))} distinct generalised blocking clauses")
    print("488 frozen matches", {k: len(v) for k, v in observed.items()})
    print("Full H4 still open.")


if __name__ == "__main__":
    main()
