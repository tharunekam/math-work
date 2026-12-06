"""Compile the sparse local deletion graph and its original 90-site consequence.

Every generated coordinate, deletion and right-half branch is checked by stock
Lean. The numerical decoder also checks the compact representation before
generating any source.
"""
import base64
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

from check_direct_classes import FULL, advance
from check_positive_right import HERE, rebuild, render_tables


SPACE = "Erdos142Interval90.SuffixSearch.OriginalSparse"
PACK = HERE / "local-trace"
PAGE = 384
GROUND = 192


def unpack():
    metadata = json.loads((PACK / "manifest.json").read_bytes())
    chunks = []
    for chunk in metadata["parts"]:
        data = base64.b64decode((PACK / chunk["file"]).read_bytes().strip(), validate=True)
        assert len(data) == chunk["bytes"] and hashlib.sha256(data).hexdigest() == chunk["sha256"]
        chunks.append(data)
    raw = b"".join(chunks)
    assert len(raw) == metadata["encoded_bytes"] and hashlib.sha256(raw).hexdigest() == metadata["encoded_sha256"]
    cursor = 0

    def take(n=1):
        nonlocal cursor
        assert cursor+n <= len(raw)
        number = int.from_bytes(raw[cursor:cursor+n], "little")
        cursor += n
        return number

    def natural():
        value = 0
        for shift in range(0, 42, 7):
            digit = take()
            value += (digit & 127) << shift
            if digit < 128:
                assert shift == 0 or digit != 0
                return value
        raise ValueError("oversized natural number")

    assert take(4) == int.from_bytes(b"SFX1", "little")
    n, k = natural(), natural()
    assert n == metadata["local_nodes"] and k == metadata["geometry"]["roots"]
    nodes = []
    for index in range(n):
        word, tag = take(3), take()
        rule, bound = divmod(tag, 32)
        assert word < 2**23 and rule <= 2
        if rule == 0:
            assert min(14, word.bit_count()) <= bound
            nodes.append((word, bound, 0, 0, ()))
            continue
        point = take()
        step = 0
        if rule == 2:
            difference, point = divmod(point, 23)
            step = difference+1
        arity = 1 if rule == 1 else 4
        assert point+(arity-1)*step < 23
        children = tuple(index-natural() for _ in range(arity))
        for j, child in enumerate(children):
            bit = 1 << (point+j*step)
            assert 0 <= child < index and word & bit
            assert nodes[child][:2] == (word ^ bit, bound-int(rule == 1))
        nodes.append((word, bound, point, step, children))
    roots = [(take(3), take(), natural()) for _ in range(k)]
    assert cursor == len(raw) and len({word for word, _, _ in roots}) == k
    assert roots == sorted(roots)
    for word, bound, index in roots:
        assert index < n and nodes[index][:2] == (word, bound)
    return metadata, nodes, roots


def run(build, prior, executable):
    meta, nodes, roots = unpack()
    stock, version = rebuild(build, prior, executable)
    shutil.copyfile(HERE / "LocalTrace.lean", build / "LocalTrace.lean")
    stock.kernel(build, "LocalTrace")
    compiled = []

    def kernel(name, deps, lines):
        header = ["import "+x for x in deps]+["", "namespace "+SPACE,
            "open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema",
            "open FourTermInterval.GroupedMask Erdos142Interval90.SuffixSearch",
            "set_option maxRecDepth 131072", "set_option maxHeartbeats 0", ""]
        (build / (name+".lean")).write_text("\n".join(header+lines+["", "end "+SPACE, ""]),
                                             encoding="utf-8", newline="\n")
        stock.kernel(build, name)
        compiled.append(name)
        return name

    table = render_tables(90, list(range(90)))
    first = next(i for i, line in enumerate(table) if line.startswith("def fastCap "))
    base = kernel("SparseOriginalRules", ["ForwardCap23", "LocalTrace", "PositiveRight", "SuffixBoundTree"],
        table[:first]+[
        "theorem interval (s : Nat → Bool) (free : Free s 23) : count s 0 23 ≤ 14 :=",
        "  bound_sound ForwardCap23.all free 0 23 (by decide)", "",
        "theorem primitive {m b : Nat} (ok : simpleCap m ≤ b) : Local 23 m b :=",
        "  fun s free sub => Nat.le_trans (refined_local interval 0 m s free sub) ok"])
    layers = defaultdict(list)
    for index, node in enumerate(nodes):
        layers[node[0].bit_count()].append(index)
    dep = base
    for size, ids in sorted(layers.items()):
        def emit_page(offset):
            lines = []
            for index in ids[offset:offset+PAGE]:
                word, bound, point, step, children = nodes[index]
                if not children:
                    proof = "primitive (by decide +kernel)"
                elif not step:
                    proof = (f"LocalTrace.by_single (word := {word}) (point := {point}) "
                             f"(b := {bound-1}) local{children[0]}")
                else:
                    proof = (f"by_progression (m := {word}) (a := {point}) (d := {step}) "
                             "(by decide) (by decide) "+" ".join(f"local{c}" for c in children))
                lines.append(f"theorem local{index} : Local 23 {word} {bound} := {proof}")
            return kernel(f"SparseLocal{size}Part{offset//PAGE}", [dep], lines)
        with ThreadPoolExecutor(max_workers=2) as pool:
            pieces = list(pool.map(emit_page, range(0, len(ids), PAGE)))
        dep = kernel(f"SparseLocalLayer{size}", pieces, [])
        print("checked local population", size, "rows", len(ids), flush=True)

    # A balanced tree indexed by physical availability mask. Each value is
    # paired with the exact local theorem produced above. Split compilation at
    # subtree boundaries so individual source files stay small.
    top_lines = []
    leaves = []
    def bank_tree(values, lines, split):
        if not values:
            return ".empty"
        if split and len(values) <= 192:
            sub = []
            name = bank_tree(values, sub, False)
            leaves.append(kernel(f"SparseBankPiece{len(leaves)}", [dep], sub))
            return name
        pivot = len(values)//2
        lo = bank_tree(values[:pivot], lines, split)
        hi = bank_tree(values[pivot+1:], lines, split)
        word, bound, index = values[pivot]
        name = f"bankNode{index}"
        lines.append(f"def {name} : BoundTree := .node {lo} {word} {bound} local{index} {hi}")
        return name

    root = bank_tree(roots, top_lines, True)
    bank = kernel("SparseOriginalBank", leaves, top_lines+[
        f"def bank : BoundTree := {root}", "def weight := score bank.lookup",
        "theorem sound : AvailabilityCatalogue.ValidScore 90 weight := score_valid (bank.oracle interval)"])
    bounds = {m: b for m,b,_ in roots}
    mask, population = meta["source"], meta["population"]
    def cap(word):
        return bounds.get(word, min(14, word.bit_count()))
    excluded = 0
    for site in range(45):
        excluded = advance(mask, excluded, site)
    initial = 45, mask, excluded, 41-population
    visited = 0
    def plan(state):
        nonlocal visited
        visited += 1
        site, past, bans, need = state
        assert need > 0
        if site == 90:
            return 1, None
        available = (FULL ^ bans) >> site
        span = 90-site
        if span <= 23:
            score = cap(available)
        else:
            split = span-23
            score = cap(available % (1<<split))+cap(available >> split)
        if score < need:
            return 1, None
        choices = [(site+1, past, bans, need)]
        bit = 1 << site
        if not bans & bit:
            choices.append((site+1, past|bit, advance(past|bit, bans, site), need-1))
        total, traces = 1, []
        for child in choices:
            size, sub = plan(child)
            total += size
            traces.append((child, sub))
        return total, traces if total > GROUND else None

    states, trace = plan(initial)
    assert states == visited == meta["constraints"]["states"]
    ground = []
    joins = []
    def statement(state):
        site,past,bans,need = state
        return (f"AvailabilityCatalogue.classify weight (fun _ => false) rows "
                f"{90-site} {site} {past} {bans} {past-mask} {need} = true")

    def branch(state, children):
        if children is None:
            tag = f"ground{len(ground)}"
            ground.append(f"theorem {tag} : {statement(state)} := by decide +kernel")
            return tag
        tags = [branch(child, sub) for child, sub in children]
        site,past,bans,need = state
        args = (f"(score := weight) (accept := fun _ => false) (table := rows) (left := {89-site}) "
                f"(point := {site}) (prior := {past}) (banned := {bans}) (code := {past-mask}) (need := {need-1})")
        if len(tags) == 1:
            term = f"AvailabilityCatalogue.classify_blocked {args} (by decide +kernel) {tags[0]}"
        else:
            term = f"AvailabilityCatalogue.classify_split {args} {tags[0]} {tags[1]}"
        tag = f"branch{len(joins)}"
        joins.append(f"private theorem {tag} : {statement(state)} := {term}")
        return tag

    top = branch(initial, trace)
    def right_part(j):
        return kernel(f"SparseRightPart{j//8}", [bank], ground[j:j+8])
    with ThreadPoolExecutor(max_workers=2) as pool:
        parts = list(pool.map(right_part, range(0, len(ground), 8)))
    end = kernel("SparseOriginalComplete", parts, joins+[
        f"theorem checked : rightCheck weight rows {population} {mask} = true := by",
        "  unfold rightCheck",
        f"  have bans : PrefixCatalogue.bans rows {mask} 45 = {excluded} := by decide +kernel",
        "  rw [bans]", "  exact "+top, "",
        f"theorem upper {{s : Nat → Bool}} (free : Free s 90) (size : count s 0 45 = {population})",
        f"    (retained : ∀ i < 45, (Nat.testBit {mask}) i = true → s i = true) : count s 0 90 ≤ 40 :=",
        "  upper_of_contained free size (by decide) (by decide) retained sound rows checked"])
    names = [(end, SPACE+".upper"),(end,SPACE+".checked"),(bank,SPACE+".sound"),
             ("LocalTrace","Erdos142Interval90.SuffixSearch.LocalTrace.by_single")]
    axioms = stock.audit(build, "AuditSparseOriginal", names)
    sources = {k: hashlib.sha256((build/(k+".lean")).read_bytes()).hexdigest() for k in sorted(compiled)}
    receipt = dict(worker=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"], compiler=version,
                   certificate=meta["encoded_sha256"], local_nodes=len(nodes), roots=len(roots), right_states=states,
                   ground=len(ground), joins=len(joins), source_mask=mask, left_population=population,
                   modules=sources, axioms=axioms, exit_status=0)
    (build / "sparse-original-receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps({k:v for k,v in receipt.items() if k!="modules"}), flush=True)


if __name__ == "__main__":
    run(*(Path(p).resolve() for p in sys.argv[1:4]))
