"""Generate bounded-size ordinary-kernel checks for one exact physical prefix."""
from census22_slices import bst_source


def enumerate_class(width, depth, key, population, caps, words, budget):
    expected = set(words)
    assert len(expected) == len(words) and 0 <= key < 2**depth <= 2**width
    assert all(w % 2**depth == key and w.bit_count() == population for w in expected)
    rows = [[] for _ in range(width)]
    for third in range(width):
        for step in range(1, min(third//2, width-third-1)+1):
            left = (1 << (third-2*step)) | (1 << (third-step)) | (1 << third)
            rows[third].append((left, 1 << (third+step)))

    def advance(past, banned, point):
        for required, excluded in rows[point]:
            if past & required == required:
                banned |= excluded
        return banned

    initial_bans = 0
    for point in range(depth):
        assert not (key & initial_bans & (1 << point))
        initial_bans = advance(key, initial_bans, point)
    initial = (depth, key, initial_bans, population-key.bit_count())
    assert initial[-1] >= 0
    found = set()

    def visit(state):
        point, past, banned, needed = state
        if needed == 0:
            assert past in expected and past not in found
            found.add(past)
            return 1, None
        if point == width or caps[width-point] < needed:
            return 1, None
        off = (point+1, past, banned, needed)
        size, subtree = visit(off)
        children = [(off, subtree)]
        if not banned & (1 << point):
            selected = past | (1 << point)
            on = (point+1, selected, advance(selected, banned, point), needed-1)
            count, subtree = visit(on)
            children.append((on, subtree))
            size += count
        size += 1
        return size, children if size > budget else None

    nodes, tree = visit(initial)
    assert found == expected
    return initial, nodes, tree


def check_prefix(width, depth, key, population, words, caps, budget, base_module,
                 namespace, prefix_module, compile_source):
    """compile_source(name, imports, namespace, lines) writes and checks one module."""
    initial, nodes, tree = enumerate_class(width, depth, key, population, caps, words, budget)
    data = prefix_module+"Data"
    lines = []
    bst_source(lines, words)
    compile_source(data, [base_module], namespace, lines)
    ground, joins = [], []

    def proposition(state):
        point, past, banned, needed = state
        return (f"ForwardCatalogue.classify fastCap (fun w => catalogue.contains w) rows "
                f"{width-point} {point} {past} {banned} {past} {needed} = true")

    def compose(state, subtree):
        if subtree is None:
            label = f"ground{len(ground):05}"
            ground.append((label, proposition(state)))
            return label
        labels = [compose(child, sub) for child, sub in subtree]
        point, past, banned, needed = state
        params = (f"(cap := fastCap) (accept := fun w => catalogue.contains w) (table := rows) "
                  f"(left := {width-point-1}) (point := {point}) (prior := {past}) "
                  f"(banned := {banned}) (code := {past}) (need := {needed-1})")
        if len(labels) == 1:
            proof = f"ForwardCatalogue.classify_blocked {params} (by decide +kernel) {labels[0]}"
        else:
            proof = f"ForwardCatalogue.classify_split {params} {labels[0]} {labels[1]}"
        name = f"join{len(joins):05}"
        joins.append((name, proposition(state), proof))
        return name

    root = compose(initial, tree)
    modules = []
    for i in range(0, len(ground), 10):
        module = prefix_module+f"Ground{i//10:03}"
        compile_source(module, [data], namespace,
            [f"theorem {label} : {typ} := by decide +kernel" for label, typ in ground[i:i+10]])
        modules.append(module)
    lines = [f"private theorem {label} : {typ} := {proof}" for label, typ, proof in joins]
    lines += [
        "theorem covered (s : Nat → Bool) (free : Free s "+str(width)+")",
        f"    (origin : mask s 0 {depth} = {key}) (size : count s 0 {width} = {population}) :",
        f"    mask s 0 {width} ∈ words := by",
        f"  apply PrefixCatalogue.covers (remaining := {width-depth}) (needed := {initial[-1]})",
        f"    Capped.ForwardCap{width-1:02}.all rows catalogue (by decide) (by decide +kernel)",
        "    (by decide +kernel) ?_ free origin size",
        "  rw [← funext fastCap_eq]",
        f"  have start : PrefixCatalogue.bans rows {key} {depth} = {initial[2]} := by decide +kernel",
        "  rw [start]", f"  exact {root}",
    ]
    compile_source(prefix_module, modules, namespace, lines)
    return {"nodes": nodes, "ground": len(ground), "start_banned": initial[2],
            "size": len(words), "modules": 2+len(modules)}
