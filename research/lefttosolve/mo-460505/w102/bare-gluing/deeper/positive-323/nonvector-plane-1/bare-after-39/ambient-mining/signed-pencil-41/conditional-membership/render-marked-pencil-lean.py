"""Render the four physical point-membership obstructions from a checked footprint.

The input contains the arithmetic certificate, the listed original signed values,
and the canonical labels obtained by the frozen physical ledger.  Membership
classes, positive labels, and exterior labels are explicit theorem hypotheses.
"""
import argparse
from collections import defaultdict, deque
import json
from pathlib import Path


def add(x, y):
    return sum(((x // (3**i) + y // (3**i)) % 3) * 3**i for i in range(7))


def opposite(x):
    return add(x, x)


def axis(x, y):
    displacement = add(x, opposite(y))
    return min(displacement, opposite(displacement))


HEADER = """import SignedThirdExclusion

namespace PlaneTranslateCertificate.PencilIncidence

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

private theorem signed_line {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D)
    (x y z : Fin 2187) (d t : Nat) (distinct : x ≠ y)
    (axis : pairAxis x.val y.val = d) (value : D d = t)
    (third : thirdLabel t x.val y.val = z.val) : I.collinear x y z := by
  obtain ⟨w, col, hw⟩ := C.through x y distinct
  rw [axis, value] at hw
  have same : w = z := Fin.ext (hw.trans third)
  exact same ▸ col

private theorem joined {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (P : Plane)
    (x y z : Fin 2187) (d t : Nat) (hx : I.member P x) (hy : I.member P y)
    (sum : D d = t) (numerals : x ≠ y ∧ pairAxis x.val y.val = d ∧ thirdLabel t x.val y.val = z.val) :
    I.member P z := I.lineClosed P x y z numerals.1 hx hy
      (signed_line I D C x y z d t numerals.1 numerals.2.1 sum numerals.2.2)

private theorem orbit_sides {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (y z : Fin 2187) (d t e f : Nat) (distinct : (0 : Fin 2187) ≠ y)
    (ax : pairAxis 0 y.val = d) (v : D d = t) (third : thirdLabel t 0 y.val = z.val)
    (value : tripleSum 0 y.val z.val = t)
    (ax₁ : pairAxis y.val z.val = e) (ax₂ : pairAxis z.val 0 = f) : D e = t ∧ D f = t := by
  obtain ⟨_, he, hf⟩ := E.sums 0 y z (signed_line I D C 0 y z d t distinct ax v third)
  rw [← ax₁, ← ax₂]
  exact ⟨he.trans value, hf.trans value⟩
"""


def theorem(row, lookup, positive, signed):
    direction, total = row["assumption"]
    assert direction == 41
    steps = row["steps"]
    raw = lambda f, x: f*2187+x
    key = lambda f, x: lookup[str(raw(f,x))]
    classes = [(key(f,x),key(f,y),key(f,z)) for f,x,y,z,e,t in steps]
    interior, exterior = (lookup[str(k)] for k in row["endpoints"])
    target = exterior
    seeds = sorted(positive & {k for rowkeys in classes for k in rowkeys} | (positive & {interior}))

    def closure(active, seeds):
        live, trace = set(seeds), []
        while True:
            old = len(live)
            for step in active:
                anchor,left,right = classes[step]
                if anchor not in live or (left in live) == (right in live):
                    continue
                reverse = right in live
                newly = left if reverse else right
                live.add(newly)
                trace.append((step,reverse,newly))
                if newly == target:
                    return trace
            if len(live) == old:
                return None

    active = list(range(len(steps)))
    for step in list(active):
        trial = [s for s in active if s != step]
        if closure(trial,seeds) is not None:
            active = trial
    for k in list(seeds):
        trial = [s for s in seeds if s != k]
        if closure(active,trial) is not None:
            seeds = trial
    trace = closure(active,seeds)
    assert trace is not None and len(trace)==len(active)
    assert all(closure([s for s in active if s!=v],seeds) is None for v in active)
    assert all(closure(active,[s for s in seeds if s!=v]) is None for v in seeds)

    referenced = set(row["endpoints"])
    for step in active:
        f,x,y,z,_,_ = steps[step]
        referenced.update(raw(f,u) for u in (x,y,z))
    representative = {}
    for i in sorted(referenced, reverse=True):
        representative[lookup[str(i)]] = i
    for i in row["endpoints"]:
        representative[lookup[str(i)]] = i

    def member(k):
        f,x = divmod(representative[k],2187)
        return f"I.member (P {f}) {x}"

    used, base, extras = set(),set(),set()
    third = add(total,opposite(41))
    arms = [axis(41,third),axis(third,0)]
    def sign(d,t):
        if t==total and d==41: return "assumed"
        if t==total and d in arms:
            extras.add(d)
        else:
            assert signed[str(d)]==t
            base.add(d)
        return f"s{d}"

    def source(f,x):
        k=key(f,x)
        if raw(f,x)==representative[k]: return f"m{k}"
        used.add((f,x,k))
        return f"(c{f}p{x}.mpr m{k})"

    facts, body = [],[]
    for pos,(step, reverse, newly) in enumerate(trace):
        f,x,y,z,_,t = steps[step]
        if reverse: y,z=z,y
        d = axis(x,y)
        assert add(x,add(y,z)) == t
        numeric=f"points{total}_{pos}"
        facts.extend([f"private theorem {numeric} :",
                      f"    ({x} : Fin 2187) ≠ {y} ∧ pairAxis {x} {y} = {d} ∧ thirdLabel {t} {x} {y} = {z} :=",
                      "  ⟨by decide, rfl, rfl⟩",""])
        expr=f"joined I D C (P {f}) {x} {y} {z} {d} {t} {source(f,x)} {source(f,y)} {sign(d,t)} {numeric}"
        if raw(f,z)!=representative[newly]:
            used.add((f,z,newly)); expr=f"c{f}p{z}.mp ({expr})"
        body.extend([f"  have m{newly} : {member(newly)} :=", f"    {expr}"])
    lines=[f"/-- Explicit marked incidences, signed sums and exteriority exclude signed total {total}. -/",
           f"theorem specimen323_excludes_41_{total} {{Plane : Type}} (I : Incidence (Fin 2187) Plane)",
           f"    (D : Nat → Nat) (C : SignedPairCompletion I D) ({'E' if extras else '_E'} : SignedEncoding I D)",
           "    (P : Nat → Plane)"]
    lines.extend(f"    (c{f}p{x} : I.member (P {f}) {x} ↔ {member(k)})" for f,x,k in sorted(used))
    lines.extend(f"    (s{e} : D {e} = {signed[str(e)]})" for e in sorted(base))
    lines.extend(f"    (m{k} : {member(k)})" for k in sorted(seeds))
    lines.extend([f"    (exterior : ¬ {member(target)}) : D 41 ≠ {total} := by", "  intro assumed"])
    if extras:
        lines.extend([f"  have sides := orbit_sides I D C E 41 {third} 41 {total} {arms[0]} {arms[1]}",
                      "    (by decide) (by decide) assumed (by decide) (by decide) (by decide) (by decide)"])
        for e in sorted(extras):
            lines.append(f"  have s{e} : D {e} = {total} := sides.{arms.index(e)+1}")
    return "\n".join(facts+lines+body+[f"  exact exterior m{target}"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("footprint", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--only", type=int, help="render only the requested signed total")
    args = parser.parse_args()
    packet = json.loads(args.footprint.read_text())
    rows = [r for r in packet["rows"] if args.only is None or r["assumption"][1] == args.only]
    assert rows
    ns = "PlaneTranslateCertificate.PencilIncidence"
    pieces = [HEADER.rstrip()]
    pieces.extend(theorem(r, packet["class_for_cell"],set(packet["positive_classes"]),packet["signed"]) for r in rows)
    pieces.append("end " + ns)
    pieces.append("\n".join("#print axioms "+ns+".specimen323_excludes_41_"+str(r["assumption"][1]) for r in rows))
    args.output.write_text("\n\n".join(pieces)+"\n")


if __name__ == "__main__":
    main()
