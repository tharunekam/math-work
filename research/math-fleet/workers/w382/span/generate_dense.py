"""Generate independently checked Lean reductions for the width-33 dense catalogue."""

WIDTH = 33
CAPS = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11]
TARGETS = [7350354871,7365648823,7969628599,7970144695,7970144731,7977791707]

def generate(out, finish):
    leaves, joins, terminal = [], [], set()
    def walk(i, code, need):
        remaining = WIDTH-i
        cap = CAPS[remaining] if remaining < len(CAPS) else remaining
        if remaining == 0 or need > cap:
            if remaining == 0 and need == 0:
                terminal.add(code)
            return (i, code, need, 1, None, None)
        off = walk(i+1, code, need)
        allowed = all(not all(code >> (i-j*d) & 1 for j in (1,2,3)) for d in range(1,i//3+1))
        on = walk(i+1, code | (1 << i), max(need-1,0)) if allowed else None
        return (i, code, need, 1+off[3]+(on[3] if on else 0), off, on)

    def emit(node):
        i, code, need, nodes, off, on = node
        prior = "[" + ",".join(str(j) for j in reversed(range(i)) if code >> j & 1) + "]"
        goal = f"classify caps targets {WIDTH-i} {i} {prior} {code} {need} = true"
        if nodes <= 960:
            name = f"leaf{len(leaves)}"
            leaves.append(f"theorem {name} : {goal} := by decide +kernel")
            return name
        absent = emit(off)
        present = "Or.inr " + emit(on) if on else "Or.inl (by decide +kernel)"
        name = f"join{len(joins)}"
        joins.append(f"private theorem {name} : {goal} :=\n  split {absent} (Bool.or_eq_true_iff.mpr ({present}))")
        return name

    tree = walk(0, 0, 19)
    root = emit(tree)
    assert sorted(terminal) == TARGETS and tree[3] == 127274
    names = []
    context = "\nnamespace Erdos142Interval90.Dense33\nopen FourTermInterval FourTermInterval.Extrema\nset_option maxHeartbeats 0\nset_option maxRecDepth 32768\n"
    for j in range(0, len(leaves), 18):
        name = f"Dense33Part{j//18:02d}"
        names.append(name)
        text = "import Dense33Base\n" + context + "\n\n".join(leaves[j:j+18]) + "\nend Erdos142Interval90.Dense33\n"
        (out/(name+".lean")).write_text(text)
    final = "".join("import " + nm + "\n" for nm in names) + context
    final += "\n\n".join(joins) + "\n\n" + finish.replace("ROOT_PROOF",root)
    (out/"Dense33Complete.lean").write_text(final)
    return dict(nodes=tree[3], checked_masks=TARGETS, leaves=len(leaves), joins=len(joins), modules=names)
