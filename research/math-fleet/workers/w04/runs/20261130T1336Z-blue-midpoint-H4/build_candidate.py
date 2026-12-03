"""Build a one-file exact H4 candidate from the pinned, accepted PR 118 foundation."""
import argparse
import hashlib
from pathlib import Path

TARGET = "OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1.H4"
SOURCE_SHA = "3b7a6bdeaa09318a00f01aa0936ff375394701df"
N = 218
ROWS = [(a, d, sum(1 << (a+j*d) for j in range(15)))
        for d in range(1, 16) for a in range(N-14*d)]


def between(source, start, end):
    return source[source.index(start):source.index(end)]


def choose(state, x):
    allowed, red = state
    prior = red
    while prior:
        bit = prior & -prior
        y = bit.bit_length()-1
        prior ^= bit
        if x != y:
            invalid = [2*x-y, 2*y-x]
            if (x+y) % 2 == 0:
                invalid.append((x+y)//2)
            for z in invalid:
                if 0 <= z < N:
                    allowed &= ~(1 << z)
    return allowed | (1 << x), red | (1 << x)


def prefix(p, depth):
    remain = (1 << N)-1
    for i in range(108, p):
        remain &= ~(1 << i)
    mask = sum(1 << (4*i) for i in range(N) if remain & (1 << i))
    init = choose(choose((remain, 0), p), 217)
    states, proofs, leaves = [], [], []
    def visit(state, expression, left):
        allowed, red = state
        k = len(states)
        name = f"s{p}_{k}"
        states.append(f"private def {name} : State := {expression}")
        if left == 0:
            leaves.append(name)
            proof = f"check_sound 218 {name} 0 (by decide +kernel)"
        else:
            best = None
            for a, d, row in ROWS:
                if row & red:
                    continue
                segment = row & allowed
                count = segment.bit_count()
                if best is None or count < best[0]:
                    best = (count, a, d, segment)
                if count == 0:
                    break
            if best is None:
                raise ValueError("satisfying assignment found")
            count, a, d, segment = best
            if count == 0:
                proof = f"conflictClosed {name} {a} {d} (by decide +kernel)"
            else:
                x = (segment & -segment).bit_length()-1
                yes = visit(choose(state, x), f"choose {name} {x}", left-1 if count>1 else left)
                if count == 1:
                    proof = f"forceClosed {name} {a} {d} {x} (by decide +kernel) {yes}"
                else:
                    no = visit((allowed & ~(1 << x), red), f"erase {name} {x}", left-1)
                    proof = f"splitClosed {name} {x} {yes} {no}"
        pn = f"closed_{name}"
        proofs.append(f"set_option maxHeartbeats 0 in\nset_option maxRecDepth 30000 in\n"
                      f"private theorem {pn} : Closed {name} :=\n  {proof}")
        return pn
    initial = f"choose (choose ⟨mask{p},0,0,0,0,0⟩ {p}) 217"
    root = visit(init, initial, depth)
    section = [f"private def mask{p} : Nat := {hex(mask)}", *states, *proofs]
    return "\n\n".join(section), root, len(leaves)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("foundation", type=Path, help="regular proof file from PR 118")
    parser.add_argument("endpoint", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--cut-depth", type=int, default=9)
    args = parser.parse_args()
    if not 0 <= args.cut_depth <= 14:
        parser.error("--cut-depth must be between 0 and 14")
    raw = args.foundation.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if blob != SOURCE_SHA:
        raise ValueError("unexpected foundation source")
    src = raw.decode()
    ep = args.endpoint.read_text()
    first = between(ep, "import ", "theorem obstruction_of_endpoint")
    common = between(src, "private def board", "private def prefix0")
    common = common.replace(between(common, "private def blankMask", "private def HasRed"), "")
    common = common.replace(between(common, "private def splitHint", "private def selectedRow"),
                            "private def fallback (s : State) (row : Nat × Nat) (_i : Nat) : Nat :=\n"
                            "  readPoint (remaining s row.1 row.2)\n\n")
    core = between(src, "  by_contra no\n  have red : NoRedTriples", "  have blank : Compatible")
    out = [first,
           "/- The following generic bitmask invariants and action-soundness proofs are reused\n"
           "from the accepted Green14 PR 118 foundation, originally adapted from the\n"
           "merged midpoint checker at d19132d916ee88e240cc7943725ae4491ee4f6f7.\n"
           "The split fallback selects the first remaining point of a shortest uncovered row. -/",
           common]
    for p in (117, 118):
        body, root, leaves = prefix(p, args.cut_depth)
        out.append(body)
        out.append(f"""private theorem obstruction{p} : BoardObstruction {p} := by
  intro c anchor finalColor interval
{core}  have blank : Compatible ⟨mask{p},0,0,0,0,0⟩ c := by
    constructor
    · intro q hq
      have outside : q < 108 ∨ {p} ≤ q := by
        by_contra! inside
        exact Bool.false_ne_true ((interval q inside.1 inside.2).symm.trans hq.2)
      have checked : ∀ t : Fin board, t.val < 108 ∨ {p} ≤ t.val →
          mask{p}.testBit (stride*t.val) = true := by decide +kernel
      exact checked ⟨q,hq.1⟩ outside
    all_goals simp
  have anchorRed : HasRed c {p} := ⟨by decide, anchor⟩
  have endRed : HasRed c 217 := ⟨by decide, finalColor⟩
  exact {root} c red blue (choose_compatible (choose_compatible blank red anchorRed) red endRed)
""")
        print(f"p={p} reflective leaves={leaves}")
    out.extend(["end Green14BlueMidpoint", f"theorem OMA.solution : {TARGET} :=\n"
                "  Green14BlueMidpoint.endpoint Green14BlueMidpoint.obstruction117\n"
                "    Green14BlueMidpoint.obstruction118"])
    # The official top-level target can use private constants only in the same file;
    # put its proof in the namespace, then export by one axiom-free exact application.
    out[-2:] = [f"theorem exactTarget : {TARGET} := endpoint obstruction117 obstruction118",
                "end Green14BlueMidpoint",
                f"theorem OMA.solution : {TARGET} := Green14BlueMidpoint.exactTarget"]
    args.output.write_text("\n\n".join(out)+"\n")


if __name__ == "__main__":
    main()
