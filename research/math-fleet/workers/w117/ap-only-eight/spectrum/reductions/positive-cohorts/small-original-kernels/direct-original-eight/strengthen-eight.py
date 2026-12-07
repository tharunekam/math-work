"""Minimize eight proven signed cubes and compile positive RUP to constructive Lean terms."""
import hashlib
import json
from pathlib import Path

here = Path(__file__).resolve().parent
inputs = here.parent.parent / "w117-checker-dec07"
source = inputs / "original.cnf"
assert hashlib.sha256(source.read_bytes()).hexdigest() == "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
original = [list(map(int, line.split()))[:-1] for line in source.read_text().splitlines()[1:]]
roster = json.loads((inputs / "roster.json").read_text())
selected = {552, 758, 761, 951, 1171, 1535, 1846, 1964}
documents = [c for c in json.loads((here / "126-checked.json").read_text())["cases"] if c["id"] in selected]

def unit_checker(db):
    incidence = [[] for _ in range(557)]
    counts = bytearray(len(c) for c in db)
    singles = []
    for h, c in enumerate(db):
        for x in c:
            incidence[278 + x].append(h)
        if len(c) == 1:
            singles.append(h)
    def check(guard):
        fact = set(guard)
        trail = list(guard)
        reason = {}
        left = counts.copy()
        conflict = None
        for index in singles:
            x = db[index][0]
            if -x in fact:
                conflict = index
                break
            if x not in fact:
                fact.add(x)
                trail.append(x)
                reason[x] = index
        for x in trail:
            if conflict is not None:
                break
            for h in incidence[278 - x]:
                left[h] -= 1
                if left[h] > 1 or any(y in fact for y in db[h]):
                    continue
                free = [y for y in db[h] if -y not in fact]
                if not free:
                    conflict = h
                    break
                assert len(free) == 1
                y = free[0]
                fact.add(y)
                trail.append(y)
                reason[y] = h
        if conflict is None:
            return None
        needed = {-x for x in db[conflict]}
        hints = []
        used = set()
        for x in reversed(trail):
            if x not in needed:
                continue
            if x not in reason:
                used.add(x)
                continue
            h = reason[x]
            hints.append(h + 1)
            needed.update(-y for y in db[h] if y != x)
        return [x for x in guard if x in used], list(reversed(hints)) + [conflict + 1]
    return check

def literal(x):
    return f"Eq (f {abs(x)-1}) Bool.{'true' if x>0 else 'false'}"

def origin(c):
    a = list(map(abs, c))
    if len(c) in (3, 17):
        family = "red" if len(c) == 3 else "blue"
        return f"m.{family} {a[0]-1} {a[1]-a[0]} (Eq.refl Bool.true)"
    if len(c) == 2:
        return f"m.pair {279-a[1]} (Eq.refl Bool.true)"
    if len(c) == 15:
        return "m.witness"
    assert len(c) == 1 and a[0] in (277,278)
    return "m.last" if a[0] == 278 else "m.previous"

def proof_body(rows, target, hints):
    params = ["a"+str(i) for i in range(len(target))]
    seen = dict(zip((-x for x in target), params))
    used = set()
    body = []
    for j, h in enumerate(hints):
        c = rows[h-1]
        assert not any(x in seen for x in c)
        unassigned = [x for x in c if -x not in seen]
        assert len(unassigned) == (0 if j+1 == len(hints) else 1)
        arguments = [seen.get(-x, "opposite") for x in c]
        used.update(arguments)
        term = "r"+str(h)+" "+" ".join(arguments)
        if unassigned:
            l = unassigned[0]
            name = "v"+str(j)
            body.append(f"    let {name} : {literal(l)} := {'yes' if l>0 else 'no'} (fun opposite => {term})")
            seen[l] = name
        else:
            body.append("    "+term)
    return ["_" if p not in used else p for p in params], body

source_core = (here/"EightDirect.lean").read_text()
out = source_core.split("namespace W117Case552",1)[0]
helpers = source_core.split("namespace W117Case552",1)[1].split("abbrev C1",1)[0]
maps = []
for doc in documents:
    identifier = doc["id"]
    assert doc["guard"] == roster[identifier]
    actions = doc["steps"][:-1]
    checker = unit_checker(original + [s[0] for s in actions])
    guard, hints = checker(doc["guard"])
    for i in reversed(range(len(guard))):
        trial = guard[:i]+guard[i+1:]
        if checker(trial) is not None:
            guard = trial
    guard, hints = checker(guard)
    actions = actions + [[[-x for x in guard], hints]]
    needed = set()
    def mark(index):
        if index in needed:
            return
        needed.add(index)
        if index > len(original):
            for h in actions[index-len(original)-1][1]:
                mark(h)
    mark(len(original)+len(actions))
    original_ids = sorted(j for j in needed if j <= len(original))
    rows = [original[j-1] for j in original_ids]
    rename = {j:i+1 for i,j in enumerate(original_ids)}
    ops = []
    for i, (target, hs) in enumerate(actions):
        source_id = len(original) + i + 1
        if source_id in needed:
            ops.append((target, [rename[h] for h in hs]))
            rows.append(target)
            rename[source_id] = len(rows)
    name = "W117Case"+str(identifier)
    lines = ["namespace "+name, helpers.rstrip()]
    for i, c in enumerate(rows,1):
        lines.append(f"abbrev C{i} (f : Nat → Bool) : Prop := "+" → ".join([literal(-x) for x in c]+["False"]))
    lines.extend(["",f"theorem historical (f : Nat → Bool) (m : W117Source.Model f) : C{len(rows)} f :="])
    for i, original_id in enumerate(original_ids,1):
        lines.append(f"  let r{i} : C{i} f := "+origin(original[original_id-1]))
    for i,(target,hs) in enumerate(ops,len(original_ids)+1):
        ps, body = proof_body(rows, target, hs)
        lines.append(f"  let r{i} : C{i} f :="+(" fun "+" ".join(ps)+" =>" if ps else ""))
        lines.extend(body)
    lines.extend([f"  r{len(rows)}", "", "end "+name, "", "#print axioms "+name+".historical", ""])
    out += "\n".join(lines)+"\n"
    maps.append(dict(id=identifier,guard=doc["guard"],strong=guard,original_rows=original_ids,steps=len(ops),hints=sum(len(x[1]) for x in ops),final=actions[-1],target=len(rows)))
(here/"EightStrong.lean").write_text(out)
assert len(maps)==8
(here/"strong-witnesses.json").write_text(json.dumps(maps,indent=2)+"\n")
print([(m["id"],len(m["strong"]),m["steps"],m["hints"]) for m in maps],flush=True)
