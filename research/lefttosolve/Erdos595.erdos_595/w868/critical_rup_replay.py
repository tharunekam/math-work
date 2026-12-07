"""Generate a Lean reflection proof for one of the 52 manifested RUP traces.

The input and proof digests are checked before trimming. The generated Lean
statement concerns every clause of the original formula. Only unused proof
steps are omitted, and the kernel verifies every remaining propagation.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path


def core_actions(lines, count):
    """Keep the nondeletion actions used in the derivation of the empty clause."""
    by_id = {}
    conclusion = None
    for line in lines:
        words = line.split()
        if not words or words[0] == 'c' or words[1] == 'd':
            continue
        values = list(map(int, words))
        cut = values.index(0)
        ident, target, hints = values[0], values[1:cut], values[cut + 1:-1]
        if values[-1] != 0 or ident <= count or ident in by_id or any(h <= 0 or h >= ident for h in hints):
            raise ValueError('Invalid or non-RUP trace')
        by_id[ident] = target, hints
        if not target:
            conclusion = ident
    if conclusion is None:
        raise ValueError('No final empty clause')
    todo, needed = [conclusion], set()
    while todo:
        i = todo.pop()
        if i > count and i not in needed:
            needed.add(i)
            todo.extend(by_id[i][1])
    ids = {i: count + k for k, i in enumerate(sorted(needed))}
    return [(by_id[i][0], [h-1 if h <= count else ids[h] for h in by_id[i][1]])
            for i in sorted(needed)]


def split_bcp(inputs, hint_ids):
    """Recover the conflict's actual implication graph, then derive its units."""
    forces = {}
    conflict = None
    for i in hint_ids:
        clause = list(dict.fromkeys(inputs[i]))
        satisfied = False
        rest, deps = [], []
        for x in clause:
            previous = forces.get(abs(x))
            if previous is None:
                rest.append(x)
            elif previous[0] == x:
                satisfied = True
                break
            else:
                deps.append(abs(x))
        if satisfied:
            continue
        if len(rest) > 1:
            raise ValueError('Unusable unit-propagation hint')
        if not rest:
            conflict = (i, deps)
            break
        lit = rest[0]
        forces[abs(lit)] = (lit, i, deps)
    if conflict is None:
        raise ValueError('Certificate exhausted without contradiction')
    needed = set()
    stack = list(conflict[1])
    while stack:
        v = stack.pop()
        if v not in needed:
            needed.add(v)
            stack.extend(forces[v][2])
    outputs, actions = {}, []
    for v, (literal, source, deps) in forces.items():
        if v not in needed:
            continue
        if inputs[source] == [literal]:
            outputs[v] = source
        else:
            outputs[v] = len(inputs) + len(actions)
            actions.append(([literal], [outputs[w] for w in deps] + [source]))
    actions.append(([], [outputs[w] for w in conflict[1]] + [conflict[0]]))
    return actions


def row(literals):
    return '[' + ', '.join(f'({abs(x)-1}, {str(x > 0).lower()})' for x in literals) + ']'


def clausewise(out, inputs, names, rules):
    """Separate reflection into individual entailments and localize row lookup."""
    needed = {i for _, ids in rules for i in ids if i < len(inputs)}
    chunks = sorted({i // 64 for i in needed})
    previous = list(inputs)
    out.write('private theorem holds_cons (a : Nat → Bool) {c : Clause} {cs : List Clause}\n')
    out.write('    (h : c.eval a = true) (hs : ∀ d ∈ cs, d.eval a = true) :\n')
    out.write('    ∀ d ∈ c :: cs, d.eval a = true := List.forall_mem_cons.mpr ⟨h, hs⟩\n\n')
    out.write('private theorem holds_nil (a : Nat → Bool) :\n')
    out.write('    ∀ d ∈ ([] : List Clause), d.eval a = true := by simp\n\n')
    # Each reflected expression contains only the hints of this derivation.
    for k, (target, ids) in enumerate(rules):
        lines = ',\n    '.join(row(previous[i]) for i in ids)
        out.write(f'def hints{k} : List Clause := [\n    {lines}]\n\n')
        out.write('set_option maxRecDepth 32768 in\nset_option maxHeartbeats 4000000 in\n')
        out.write(f'theorem check{k} : rup {row(target)} hints{k} = true := by rfl\n\n')
        previous.append(target)
    out.write('set_option maxRecDepth 32768 in\nset_option maxHeartbeats 4000000 in\n')
    out.write('theorem formula_unsat : formula.Unsat := by\n  intro a\n  cases h : formula.eval a with\n')
    out.write('  | false => rfl\n  | true =>\n    exfalso\n')
    out.write("    have sat : ∀ c ∈ formula.clauses, c.eval a = true := Array.all_eq_true'.mp h\n")
    for k in chunks:
        out.write(f'    have partSat{k} (c : Clause) (hc : c ∈ {names[k]}) : c.eval a = true := by\n')
        out.write('      apply sat c\n      simp [formula, hc]\n')
    for i in sorted(needed):
        k, j = divmod(i, 64)
        out.write(f'    have c{i} : CNF.Clause.eval a {row(inputs[i])} = true :=\n')
        out.write(f'      partSat{k} _ (Array.getElem_mem (xs := {names[k]}) (i := {j}) (by decide))\n')
    for k, (target, ids) in enumerate(rules):
        i = len(inputs) + k
        chain = 'holds_nil a'
        for h in reversed(ids):
            chain = f'holds_cons a c{h} ({chain})'
        out.write(f'    have c{i} := rup_sound {row(target)} hints{k} check{k} a ({chain})\n')
    out.write(f'    exact Bool.false_ne_true c{len(previous)-1}\n\n')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for n in ('cnf', 'lrat', 'output'):
        ap.add_argument(n, type=Path)
    ap.add_argument('--namespace', required=True)
    ap.add_argument('--checker-module', default='W868Draft.UnitPropagation')
    ap.add_argument('--clausewise', action='store_true')
    ap.add_argument('--split-bcp', action='store_true')
    args = ap.parse_args()
    manifest = json.loads(Path(__file__).with_name('critical-lower-sat.json').read_text())
    m = manifest['cases'][args.cnf.stem]
    data = args.cnf.read_bytes()
    if hashlib.sha256(data).hexdigest() != m['cnf_sha256']:
        raise ValueError('Wrong DIMACS digest')
    opener = gzip.open if args.lrat.suffix == '.gz' else open
    with opener(args.lrat, 'rb') as f:
        if hashlib.file_digest(f, 'sha256').hexdigest() != m['lrat_sha256']:
            raise ValueError('Wrong LRAT digest')
    raw = [list(map(int, s.split())) for s in data.decode().splitlines() if s and s[0] not in 'pc']
    if len(raw) != m['clauses'] or any(not c or c[-1] != 0 or 0 in c[:-1] for c in raw):
        raise ValueError('Bad DIMACS data')
    with opener(args.lrat, 'rt') as f:
        rules = core_actions(f, len(raw))
    if args.split_bcp:
        if len(rules) != 1 or rules[0][0]:
            raise ValueError('--split-bcp needs a single final empty-clause addition')
        rules = split_bcp([c[:-1] for c in raw], rules[0][1])
    with args.output.open('w') as out:
        out.write(f'module\nprelude\npublic import {args.checker_module}\n\n@[expose] public section\n\n')
        out.write(f'namespace {args.namespace}\n\nopen Std.Sat W868.UnitPropagation\n\n')
        out.write(f'/- {args.cnf.stem}\nDIMACS SHA-256 {m["cnf_sha256"]}\nLRAT SHA-256 {m["lrat_sha256"]}\n-/\n\n')
        names = []
        for k in range(0, len(raw), 64):
            name = f'part{k//64}'
            names.append(name)
            body = ',\n  '.join(row(c[:-1]) for c in raw[k:k+64])
            out.write(f'def {name} : Array Clause := #[\n  {body}]\n\n')
        out.write('def formula : CNF Nat := ⟨' + ' ++ '.join(names) + '⟩\n\n')
        if args.clausewise:
            clausewise(out, [c[:-1] for c in raw], names, rules)
        else:
            actions = [f'⟨{row(t)}, {hs}⟩' for t, hs in rules]
            out.write('def rules : List Rule := [\n  ' + ',\n  '.join(actions) + ']\n\n')
            out.write('set_option maxRecDepth 32768 in\nset_option maxHeartbeats 4000000 in\n')
            out.write('theorem formula_unsat : formula.Unsat := unsat_of_verify formula rules (by rfl)\n\n')
        out.write(f'end {args.namespace}\n\n#print axioms {args.namespace}.formula_unsat\n')


if __name__ == '__main__':
    main()
