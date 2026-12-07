import FieldQuotaSites

namespace Erdos132.FieldQuota
open Erdos132.PlanarGram (Plane sqDist sqDist_coords)
open Finset

theorem gram_difference (a b c p q : Plane) :
    let A := sqDist a b
    let C := sqDist a c
    let T := A+C-sqDist b c
    let h := (sqDist p a-sqDist p b)-(sqDist q a-sqDist q b)
    let k := (sqDist p a-sqDist p c)-(sqDist q a-sqDist q c)
    (4*A*C-T*T)*sqDist p q=C*h*h-T*h*k+A*k*k := by
  simp only [sqDist_coords]
  ring

/-- The numerical strict witness is a genuine pair longer than the measured
diameter. The shared positive squared scale is arbitrary. -/
theorem actual_longer {r : Root} {a b c u v : Nat} (atAnchor : r.anchor=(a,b,c))
    (A B C p q : Plane) {s : ℝ} (pos : 0<s)
    (ab : sqDist A B=s*(edge r a b : ℝ)) (ac : sqDist A C=s*(edge r a c : ℝ))
    (bc : sqDist B C=s*(edge r b c : ℝ))
    (pa : sqDist p A=s*(spoke r u a : ℝ)) (pb : sqDist p B=s*(spoke r u b : ℝ))
    (pc : sqDist p C=s*(spoke r u c : ℝ)) (qa : sqDist q A=s*(spoke r v a : ℝ))
    (qb : sqDist q B=s*(spoke r v b : ℝ)) (qc : sqDist q C=s*(spoke r v c : ℝ))
    (witness : longer r (u,v)=true) : 9*s<sqDist p q := by
  let x := edge r a b
  let y := edge r a c
  let t := x+y-edge r b c
  let g := 4*x*y-t*t
  let U := fun w => x+spoke r w a-spoke r w b
  let V := fun w => y+spoke r w a-spoke r w c
  let h := U u-U v
  let k := V u-V v
  let n := y*h*h-t*h*k+x*k*k
  have good : (0:ℤ)<g ∧ 9*g<n := by
    unfold longer at witness
    rw [atAnchor] at witness
    exact of_decide_eq_true witness
  have gg : 0<(g:ℝ) := by exact_mod_cast good.1
  have hi : 9*(g:ℝ)<(n:ℝ) := by exact_mod_cast good.2
  have ar := gram_difference A B C p q
  dsimp only at ar
  rw [ab,ac,bc,pa,pb,pc,qa,qb,qc] at ar
  have e : s^2*((g:ℝ)*sqDist p q-s*(n:ℝ))=0 := by
    dsimp only [g,n,x,y,t,h,k,U,V]
    push_cast
    linear_combination ar
  have reduced := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 pos.ne')
  apply (mul_lt_mul_left₀ gg).mp
  calc
    (g:ℝ)*(9*s) = s*(9*(g:ℝ)) := by ring
    _ < s*(n:ℝ) := mul_lt_mul_of_pos_left hi pos
    _ = (g:ℝ)*sqDist p q := (sub_eq_zero.mp reduced).symm

/-- Any checked quota row with the indicated decoded chart is inconsistent
with the global diameter cap on the actual exterior sites. -/
theorem impossible_diameter (sites : Finset Plane) (word : Plane → Nat)
    {r : Root} {g : RadiusClass} {a b c : Nat} (atAnchor : r.anchor=(a,b,c))
    (A B C : Plane) {s : ℝ} (pos : 0<s)
    (ab : sqDist A B=s*(edge r a b : ℝ)) (ac : sqDist A C=s*(edge r a c : ℝ))
    (bc : sqDist B C=s*(edge r b c : ℝ))
    (spokes : ∀ p∈sites, sqDist p A=s*(spoke r (word p) a : ℝ) ∧
      sqDist p B=s*(spoke r (word p) b : ℝ) ∧ sqDist p C=s*(spoke r (word p) c : ℝ))
    (bound : ∀ p∈sites, ∀ q∈sites, sqDist p q≤9*s)
    (checked : r.check=true) (group : g∈r.groups) (covers : ∀ p∈sites, word p∈g.stars)
    (injective : Set.InjOn word (sites : Set Plane)) (count : sites.card=11-r.size)
    (quota : admissible r (selectedWords sites word g.stars)=true) : False := by
  obtain ⟨p,hp,q,hq,_,w⟩ := long_pair_of_sites sites word checked group covers injective count quota
  obtain ⟨pa,pb,pc⟩ := spokes p hp
  obtain ⟨qa,qb,qc⟩ := spokes q hq
  exact (not_lt_of_ge (bound p hp q hq))
    (actual_longer atAnchor A B C p q pos ab ac bc pa pb pc qa qb qc w)

end Erdos132.FieldQuota

#print axioms Erdos132.FieldQuota.gram_difference
#print axioms Erdos132.FieldQuota.actual_longer
#print axioms Erdos132.FieldQuota.impossible_diameter
