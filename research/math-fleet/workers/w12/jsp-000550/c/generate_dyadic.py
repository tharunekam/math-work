"""Write auditable elementary certificates for the seven fixed irrational roots.

Every generated claim uses Lean's kernel. The generator and all its arithmetic
are untrusted inputs. A coefficient or hint error makes verification fail.
"""
from bisect import bisect_right
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parent
SCALE = 10**150
BLOCKS = 200
RATIOS = ((1, 2), (1, 3), (1, 4), (1, 6), (1, 12), (2, 3), (3, 4))


def lower_endpoint(a, b):
    lo, hi = SCALE, 2*SCALE
    while hi-lo > 1:
        mid = (lo+hi)//2
        if a*mid**5 <= b*SCALE**5:
            lo = mid
        else:
            hi = mid
    assert a*lo**5 < b*SCALE**5 < a*hi**5
    return lo


def hints(L):
    numerator, denominator = L, SCALE
    old, current = (0, 1), (1, 0)
    convergents = []
    while denominator:
        digit, remainder = divmod(numerator, denominator)
        pair = (old[0]+digit*current[0], old[1]+digit*current[1])
        convergents.append(pair)
        old, current = current, pair
        numerator, denominator = denominator, remainder
    den = [q for p,q in convergents]
    for j in range(BLOCKS):
        u,v = convergents[bisect_right(den,2**j)-1]
        inv = 0 if v==1 else pow(u,-1,v)
        yield u,v,inv


def generate(a,b):
    L = lower_endpoint(a,b)
    module = f'DyadicRatio{a}To{b}'
    rs = f'({b}/{a}:ℝ)' if a!=1 else f'({b}:ℝ)'
    hs = ',\n  '.join(f'⟨{u},{v},{inv}⟩' for u,v,inv in hints(L))
    source = f"""import DyadicCoverage

/-! Closed, independently verifiable certificate for the ratio {b}/{a}. -/
namespace {module}
open JSP550Dyadic JSP550Collision
private def L : ℤ := {L}
private def S : ℤ := 10^150
private def hs : List Hint := [
  {hs}]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem valid : cover L S 1 hs = true := by decide +kernel

theorem certificate : ∃ (l s : ℤ) (hints : List Hint), 0 < s ∧
    (l:ℝ)/(s:ℝ) < fifthRoot {rs} ∧ fifthRoot {rs} < ((l:ℝ)+1)/(s:ℝ) ∧
    cover l s 1 hints = true ∧ (10^60:ℤ) < 2^hints.length := by
  have h := admissible_root_spec (r := {rs}) (by norm_num [admissible])
  refine ⟨L,S,hs,by decide,?_,?_,valid,by decide +kernel⟩
  · apply lt_of_pow_lt_pow_left₀ 5 (zero_le_one.trans h.2.1.le)
    rw [h.2.2.2]
    norm_num [L,S]
  · apply lt_of_pow_lt_pow_left₀ 5 (by norm_num [L,S])
    rw [h.2.2.2]
    norm_num [L,S]

#print axioms certificate
end {module}
"""
    if (a,b) in ((2,3),(3,4)):
        source = source.replace("import DyadicCoverage", "import DyadicSegments", 1)
        rows = list(hints(L))
        parts = []
        names = []
        for i in range(0, BLOCKS, 25):
            name = f"part{i}"
            block = ',\n  '.join(f'⟨{u},{v},{inv}⟩' for u,v,inv in rows[i:i+25])
            parts.append(f"private def {name} : List Hint := [\n  {block}]\n\n"
                         "set_option maxRecDepth 200000 in\nset_option maxHeartbeats 10000000 in\n"
                         f"private theorem ok{i} : cover L S (2^{i}) {name} = true := by decide +kernel\n")
            names.append(name)
        full = names[-1]
        for name in reversed(names[:-1]):
            full = f"({name} ++ {full})"
        decl = "\n".join(parts) + f"\nprivate def hs := {full}\n\nprivate theorem valid : cover L S 1 hs = true := by\n  unfold hs\n"
        for i in range(0,BLOCKS-25,25):
            decl += f"  apply join_segments ok{i}\n"
        decl += f"  exact ok{BLOCKS-25}\n"
        source = source[:source.index("private def hs")] + decl + source[source.index("\ntheorem certificate"):]
    (DIRECTORY/(module+'.lean')).write_text(source)


if __name__=='__main__':
    for a,b in RATIOS:
        generate(a,b)
