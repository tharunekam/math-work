"""Read the rendered Lean tables and compare them to both frozen topologies and all slot digests."""
import hashlib
import json
from collections import Counter, defaultdict, deque
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
UPSTREAM = ROOT / "c3333-counter-template-certificate-v1"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def semantic_digest(value):
    return digest(json.dumps(value, separators=(",", ":")).encode())


def check(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path, expected):
    data = path.read_bytes()
    check(digest(data) == expected, path)
    return json.loads(data)


def sides(boundary, terminal, gates):
    left = list(boundary)
    right = [literal for literal, count in terminal for _ in range(count)]
    for weight, _, inputs, s, c in gates:
        left.extend([s, c, c] * weight)
        right.extend(inputs * weight)
    return left, right


def main():
    text = (HERE / "CounterTemplateInstances35Review.lean").read_text()
    graphs = read_json(UPSTREAM / "templates.json", "76fa90cd4b044918abb84102257a80c12ffc3bc1c607425a2fb19e22113ef6d8")
    upstream = read_json(UPSTREAM / "VERIFIED.json", "e3a1d855a1330cef11c9ed60f72837d62c8e17b9751c21dcfd4811d3864b0f4d")
    slot_data = (UPSTREAM / "slots.jsonl").read_bytes()
    check(digest(slot_data) == "08375ee5ea051eddbc1dd1b488d933aee8bcf7a3d1be697073f0674e912471ef", "slots digest")
    slots = [json.loads(line) for line in slot_data.splitlines()]
    previous = {r["label"]:r for r in upstream["slot_digests"]}
    result, concrete_count = {}, 0
    for family in ["area", "axis"]:
        graph = graphs[family]
        bp = re.search(rf"def {family}Boundary : List \(Signed ℕ\) :=\n  \(List.range (\d+)\).map \(fun i => wire \(i \+ 1\)\)", text)
        arity = int(bp.group(1))
        check(arity == graph["arity"], "boundary ordering")
        gate_text = re.search(rf"def {family}Ledger : .*? := \[\n(.*?)\n\]", text, re.S).group(1)
        gates = []
        for line in gate_text.splitlines():
            m = re.fullmatch(r"  \((\d+), \.(half|full)((?: \(wire \d+\))+)\),?", line)
            check(m is not None, line)
            weight, kind = int(m[1]), m[2]
            ids = list(map(int, re.findall(r"\(wire (\d+)\)", m[3])))
            check(len(ids) == {"half":4, "full":5}[kind] and all(i>0 for i in ids), line)
            gates.append((weight, kind, ids[:-2], *ids[-2:]))
        adj = lambda wire: -wire if wire <= arity else wire - arity
        check(len(gates) == len(graph["gates"]), family)
        for i, ((wt, _, ins, s, c), (level, *refs)) in enumerate(zip(gates, graph["gates"], strict=True)):
            check(wt == 2**level and [adj(v) for v in ins] == refs, (family, i))
            check([adj(s), adj(c)] == [2*i+1, 2*i+2], (family, i, "outputs"))
        tail = re.search(rf"def {family}Terminal : List \(Signed ℕ\) :=\n(.*?)\n\n", text, re.S).group(1)
        terminal = [(int(x),int(w)) for x,w in re.findall(r"copies \[wire (\d+)\] (\d+)", tail)]
        check(terminal == [(arity+ref,2**k) for k,ref in enumerate(graph["outputs"])], "terminal words")
        left, right = sides(range(1,arity+1), terminal, gates)
        check(len(left) == len(right) == {"axis":385,"area":640}[family] and Counter(left) == Counter(right), "weighted incidence")
        # For these tables every abstract ordinal is in 1..255. The same fixed binary
        # cuts as the Lean checker therefore group exactly equal ordinals.
        check(max(left+right) < 256, "key range")
        def radix(n, base, seq):
            if n == 0:
                return seq
            mid = base + 2**(n-1)
            return radix(n-1,base,[x for x in seq if x < mid]) + radix(n-1,mid,[x for x in seq if x >= mid])
        check(radix(8,0,left) == radix(8,0,right) == sorted(left), "fixed-depth partition certificate")
        positions = defaultdict(deque)
        for i,v in enumerate(left):
            positions[v].append(i)
        perm = [positions[v].popleft() for v in right]
        check(sorted(perm) == list(range(len(left))) and [left[i] for i in perm] == right, "position bijection")
        labels = []
        for slot in (s for s in slots if s["template"] == family):
            labels.append(slot["label"])
            lo, hi = slot["allocation"]
            def subst(v):
                return slot["boundary"][v-1] if v<=arity else lo-1+(v-arity)
            instance = [[wt.bit_length()-1,[subst(v) for v in ins],subst(s),subst(c)] for wt,_,ins,s,c in gates]
            check(semantic_digest(instance) == previous[slot["label"]]["ordered_gates_sha256"], slot["label"])
            check([subst(v) for v,_ in terminal] == slot["outputs"], slot["label"])
            check([subst(left[i]) for i in perm] == [subst(v) for v in right], "signed substitution")
            concrete_count += len(instance)
        result[family] = {"abstract_gates":len(gates),"boundary":arity,"terminal_bits":len(terminal),
            "weighted_occurrences_per_side":len(left),"max_wire_ordinal":max(left),
            "abstract_left_occurrence_sha256":semantic_digest(left),"abstract_right_occurrence_sha256":semantic_digest(right),
            "right_to_left_position_permutation_sha256":semantic_digest(perm),"concrete_slots_matched":labels}
    check(len(previous)==len(slots)==20 and concrete_count==988, "coverage")
    print(json.dumps({"status":"rendered topology and incidence checks passed","source_sha256":digest(text.encode()),
        "templates":result,"concrete_ordered_gate_digests_matched":20,"concrete_gate_instances_compared":988,
        "saved_CNF_equality_checked_here":False,"lean_executed":False,"kernel_accepted":False},indent=2))


if __name__ == "__main__":
    main()
