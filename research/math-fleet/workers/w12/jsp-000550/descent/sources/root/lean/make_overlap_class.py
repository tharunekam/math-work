"""Generate finite membership predicates from every signed compare, with CRT and group implications."""
from pathlib import Path
import json
H=Path(__file__).resolve().parent;D=H.parent/'root7-orientation'
r=json.loads((D/'prime37.json').read_text());s=json.loads((D/'prime829.json').read_text())
assert len(r['comparisons'])==4 and len(s['comparisons'])==32
B=[list(a)for a,w,_,_ in s['comparisons']];C=[col for a,w,_,col in s['comparisons']];B1=[w for a,w,_,L in r['comparisons']if L]
def arr(a):return str(a).replace('(','[').replace(')',']')
text="""import Mathlib.Tactic
/-! Final signed residue computation for the unique Jacobian class modulo 24. The
certified number-field reductions, norm sign, and full candidate inclusion are
external arithmetic inputs. No claim of point uniqueness is made. -/
namespace JSP000550.OverlapClass
"""
text+='def rows37 : List (List Nat × Bool) := ['+', '.join('('+arr(w)+', '+str(bool(L)).lower()+')'for a,w,_,L in r['comparisons'])+']\n'
text+='def rows829 : List (List Nat × Bool) := ['+', '.join('('+arr(a)+', '+str(bool(L)).lower()+')'for a,w,_,L in s['comparisons'])+']\n'
text+="""
theorem cut37 : rows37.all (fun (v, ok) => !ok || v == [2,0,1,1]) = true := by decide
theorem cut829 : rows829.all (fun (v, ok) =>
    !ok || v.map (· % 8) == [2,0,1,6]) = true := by decide

theorem mixed_congruences (a b c d : ℤ)
    (h₈ : a % 8 = 2 ∧ b % 8 = 0 ∧ c % 8 = 1 ∧ d % 8 = 6)
    (h₃ : a % 3 = 2 ∧ b % 3 = 0 ∧ c % 3 = 1 ∧ d % 3 = 1) :
    a % 24 = 2 ∧ b % 24 = 0 ∧ c % 24 = 1 ∧ d % 24 = 22 := by
  rcases h₈ with ⟨ha,hb,hc,hd⟩
  rcases h₃ with ⟨ia,ib,ic,id⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem class_difference {A : Type*} [AddCommGroup A] (a b c d u v w z : ℤ)
    (P Q R S : A) (hm : a % 24 = u % 24 ∧ b % 24 = v % 24 ∧
      c % 24 = w % 24 ∧ d % 24 = z % 24) :
    ∃ T : A, a • P + b • Q + c • R + d • S -
      (u • P + v • Q + w • R + z • S) = (24 : ℤ) • T := by
  rcases hm with ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨((a-u)/24) • P + ((b-v)/24) • Q + ((c-w)/24) • R + ((d-z)/24) • S, ?_⟩
  have hA : 24 * ((a-u)/24) = a-u := by omega
  have hB : 24 * ((b-v)/24) = b-v := by omega
  have hC : 24 * ((c-w)/24) = c-w := by omega
  have hD : 24 * ((d-z)/24) = d-z := by omega
  simp only [smul_add, smul_smul, hA, hB, hC, hD, sub_smul]
  abel
#print axioms cut37
#print axioms cut829
#print axioms mixed_congruences
#print axioms class_difference
end JSP000550.OverlapClass
"""
print(text,end='')
