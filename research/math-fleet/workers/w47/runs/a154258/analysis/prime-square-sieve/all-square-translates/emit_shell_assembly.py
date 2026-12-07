"""Join disjoint certified intervals and connect the combined result to the registered square clause."""
import argparse
import json
from pathlib import Path
from certified_menus import check_input

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("menus", type=Path)
parser.add_argument("out", type=Path)
args = parser.parse_args()
check_input(args.menus)
roots = [int(line.split(maxsplit=1)[0]) for line in args.menus.open()]
assert roots == sorted(set(roots)) and roots[0] == 1732051 and roots[-1] < 2000001
unit = 8
headers = "@[expose] public section\nnamespace SunA154258.RegisteredRanges\n"
def save(name, imports, body):
    text = "module\nprelude\n" + "".join("public import " + m + "\n" for m in imports)
    (args.out / (name + ".lean")).write_text(text + headers + body + "\nend SunA154258.RegisteredRanges\n")
nodes = []
for start in range(0, len(roots), unit):
    g = start // unit
    nxt = roots[start + unit] if start + unit < len(roots) else 2000001
    nodes.append((f"SunShellRange{g:04d}", f"band_{g}", roots[start], nxt))
order = []
level = 0
while len(nodes) > 1:
    new = []
    for j in range(0,len(nodes),2):
        if j + 1 == len(nodes):
            new.append(nodes[j])
            continue
        lm, lt, lo, mid = nodes[j]
        rm, rt, begin, top = nodes[j + 1]
        assert begin == mid
        name = f"SunShellJoin{level:02d}N{j//2:04d}"
        theorem = f"block_{lo}_{top}"
        body = f"""
theorem {theorem} (no_divisor : exclusion) (m : Nat) (low : {lo}≤m) (high : m<{top})
    (prime : PrimeSquareGap.Prime m) : property m := by
  by_cases h : m<{mid}
  · exact {lt} no_divisor m low h prime
  · exact {rt} no_divisor m (by omega) high prime
"""
        save(name,[lm,rm],body)
        new.append((name,theorem,lo,top))
        order.append(name)
    nodes=new
    level+=1
name,theorem,lo,hi=nodes[0]
assert (lo,hi) == (1732051,2000001)
cert="SunGlobalDivisorExclusion"
save(cert,["CertifiedMenuRow","SunGlobalFactorialRelation","SunGlobalInverseIdentity","SunNumericalProductRelation"],"""
theorem globally_excluded : ∀ d, 2≤d → d<2097154 → d∣MenuProducts.allProducts → d=1 := by
  rw [MenuProducts.all_products_value]
  exact CertifiedMenuRow.excluded_from_inverse _ GlobalMenuTrial.numberInverse
    GlobalMenuTrial.numberFactorial 21 FactorialRelation.factorial_value GlobalMenuTrial.inverse_identity

#print axioms globally_excluded
""")
terminal="SunCompleteSquareRange"
save(terminal,[name,cert,"SunBoundedSquareClause"],f"""
/-- Every eligible translate has an explicit eligible odd prime below the square
for every prime root in the stated range. -/
theorem complete_range (m : Nat) (low : {lo}≤m) (high : m<{hi})
    (prime : PrimeSquareGap.Prime m) : property m :=
  {theorem} globally_excluded m low high prime

theorem complete_registered (m : Nat) (low : {lo}≤m) (high : m<{hi}) :
    BoundedSquareClause.Registered m := by
  intro n i j large prime cap hi hj par eq
  exact BoundedSquareClause.of_below m (complete_range m low high prime)
    n i j large prime cap hi hj par eq

#print axioms complete_range
#print axioms complete_registered
""")
plan=dict(root_groups=(len(roots)+unit-1)//unit, roots=len(roots), order=order, exclusion=cert, terminal=terminal)
(args.out/"global-shell-assembly.json").write_text(json.dumps(plan,indent=2)+"\n")
print(f"{len(order)} interval joins for {len(roots)} roots")
