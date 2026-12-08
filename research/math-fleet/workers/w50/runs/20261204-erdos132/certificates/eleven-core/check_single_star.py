"""Validate all geometric witnesses and optionally emit the five Lean trie pages."""
import argparse
import hashlib
import json
from itertools import combinations
from pathlib import Path


def matrix(word, size):
    pairs = list(combinations(range(size), 2))
    if len(word) != len(pairs):
        raise ValueError("wrong packed table length")
    return {pair: int(c) for pair, c in zip(pairs, word)}


def verify(packet, bank):
    root = matrix(bank[packet["root"]][2], 9)
    if packet["word"] != bank[packet["root"]][2]:
        raise ValueError("wrong root")
    rules = packet["rules"]
    checked = set()
    for i, rule in enumerate(rules):
        marked = rule["indices"]
        labels = rule["labels"]
        if len(marked) != len(labels) or len(set(marked)) != len(marked):
            raise ValueError(f"malformed rule {i}")
        if any(not 0 <= v < 9 for v in marked) or any(not 0 <= c < 5 for c in labels):
            raise ValueError(f"out-of-range literal in rule {i}")
        edges = dict(root)
        edges.update({(v, 9): c for v, c in zip(marked, labels)})
        proof = rule["witness"]
        if proof["kind"] == "forbidden":
            kind, n, word = bank[proof["id"]]
            sites, colours = proof["site"], proof["colour"]
            if kind != "F" or len(sites) != n or len(set(sites)) != n:
                raise ValueError(f"invalid forbidden model in {i}")
            if len(colours) != 4 or len(set(colours)) != 4 or not set(colours) <= set(range(5)):
                raise ValueError(f"invalid colour injection in {i}")
            for (a, b), label in matrix(word, n).items():
                if edges[tuple(sorted((sites[a], sites[b])))] != colours[label]:
                    raise ValueError(f"embedding mismatch in rule {i}")
        elif proof["kind"] == "two_circles":
            poles, common = proof["poles"], proof["common"]
            if len(poles) != 2 or len(common) != 3 or len(set(poles + common)) != 5:
                raise ValueError(f"wrong circle witness in {i}")
            for pole in poles:
                if len({edges[tuple(sorted((pole, x)))] for x in common}) != 1:
                    raise ValueError(f"circle radii differ in rule {i}")
        else:
            raise ValueError(f"unknown geometric witness in {i}")

    def walk(tree, prefix):
        if isinstance(tree, int):
            if not 0 <= tree < len(rules):
                raise ValueError("invalid leaf index")
            r = rules[tree]
            if any(i >= len(prefix) or prefix[i] != c for i,c in zip(r["indices"],r["labels"])):
                raise ValueError("leaf uses an unassigned or mismatching literal")
            checked.add(tree)
            return 0, 1
        if len(prefix) == 9 or len(tree) != 5:
            raise ValueError("invalid five-way tree")
        descendants = [walk(child, prefix + [c]) for c,child in enumerate(tree)]
        return 1 + sum(x for x,_ in descendants), sum(y for _,y in descendants)
    nodes, leaves = walk(packet["tree"], [])
    if len(checked) != len(rules):
        raise ValueError("unreferenced geometric rules")
    return {"rules": len(rules), "internal_nodes": nodes, "terminal_nodes": leaves,
            "admissible_full_stars": 0}


def lean_files(packet, output):
    output.mkdir(parents=True, exist_ok=True)
    opts = "set_option maxRecDepth 131072\nset_option maxHeartbeats 0\n"
    namespace = "namespace Erdos132.StarRoot5523\nopen Erdos132.StarTrie\n"
    end = "\nend Erdos132.StarRoot5523\n"
    rlines = ["[" + ",".join(f"({i},{c})" for i,c in zip(r["indices"],r["labels"])) + "]"
              for r in packet["rules"]]
    (output / "StarRoot5523Rules.lean").write_text(
        "import StarTrie\n" + namespace + opts + "def rules : Array Rule := #[\n" + ",\n".join(rlines) + "]\n" + end)
    def expression(t):
        return f"(.leaf {t})" if isinstance(t, int) else "(.split " + " ".join(map(expression,t)) + ")"
    def context(prefix):
        return "[" + ",".join(f"({i},{prefix[i]})" for i in reversed(range(len(prefix)))) + "]"

    def page_proofs(tree, prefix, declarations):
        suffix = "".join(map(str, prefix))
        page, passed = "page" + suffix, "pass" + suffix
        goal = f"verify rules {len(prefix)} {context(prefix)} {page}=true"
        if len(prefix) == 3 or isinstance(tree, int):
            body, proof = expression(tree), "by decide"
        else:
            children = [page_proofs(child, prefix + (colour,), declarations)
                        for colour, child in enumerate(tree)]
            body = ".split " + " ".join(child[0] for child in children)
            tests = [f"verify rules {len(prefix) + 1} {context(prefix + (colour,))} {child[0]}"
                     for colour, child in enumerate(children)]
            test = tests[-1]
            for left in reversed(tests[:-1]):
                test = f"({left} && {test})"
            rewrites = ",".join(child[1] for child in children)
            proof = f"by\n  change {test} = true\n  rw [{rewrites}]"
        declarations.append(f"def {page} : Certificate := {body}\n"
                            f"theorem {passed} : {goal} := {proof}\n")
        return page, passed

    for i, tree in enumerate(packet["tree"]):
        declarations = []
        _, passed = page_proofs(tree, (i,), declarations)
        module = f"StarRoot5523Page{i}"
        (output / f"{module}.lean").write_text(
            "import StarRoot5523Rules\n" + namespace + opts + "\n".join(declarations) + end +
            f"#print axioms Erdos132.StarRoot5523.{passed}\n")
    (output / "StarRoot5523.lean").write_text(
        "".join(f"import StarRoot5523Page{i}\n" for i in range(5)) + namespace +
        "def tree : Certificate := .split page0 page1 page2 page3 page4\n" +
        "theorem covers (f : Nat → Nat) (range : ∀ i, f i<5) :\n" +
        "    ∃ (i : Nat) (r : Rule), rules[i]?=some r ∧ ∀ (l : Literal), l ∈ r → f l.1=l.2 := by\n" +
        "  apply sound rules tree f range 0 []\n" +
        "  · change (verify rules 1 [(0,0)] page0 && (verify rules 1 [(0,1)] page1 && " +
        "(verify rules 1 [(0,2)] page2 && (verify rules 1 [(0,3)] page3 && verify rules 1 [(0,4)] page4)))) = true\n" +
        "    rw [pass0,pass1,pass2,pass3,pass4]\n" +
        "  · simp\n" + end + "#print axioms Erdos132.StarRoot5523.covers\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("catalog", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--lean-output", type=Path)
    args = parser.parse_args()
    raw = args.catalog.read_bytes()
    digest = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    packet = json.loads(args.certificate.read_text())
    if digest != packet["catalogue_blob"]:
        raise ValueError("catalogue blob differs from the pinned input")
    bank = {int(i):(tag,int(n),w) for i,tag,n,w in map(str.split,raw.decode().splitlines())}
    print(json.dumps(verify(packet,bank),sort_keys=True))
    if args.lean_output:
        lean_files(packet,args.lean_output)
