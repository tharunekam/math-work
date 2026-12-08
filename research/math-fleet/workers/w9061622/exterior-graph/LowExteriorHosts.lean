module
public import ExteriorGraphTransfer
import all ExteriorGraphTransfer
@[expose] public section
namespace Erdos552.ExteriorGraph

private theorem list_mono {A : Type} (l : List A) {f g : A → Nat} (h : ∀ a, f a ≤ g a) :
    onList f l ≤ onList g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (h a) ih

private theorem sum_mono {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finiteSum f ≤ finiteSum g := list_mono _ h

private theorem list_term {A : Type} (l : List A) (f : A → Nat) (a : A) (ha : a ∈ l) :
    f a ≤ onList f l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.mem_cons] at ha
    rcases ha with rfl | h
    · simp [onList]
    · have := ih h; change f a ≤ f b + onList f l; omega

private theorem term_le {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ finiteSum f :=
  list_term _ f i (List.mem_finRange i)

variable {p s q : Nat}

def weightGroup (F : Family p s q) (t : Nat) (v : Fin s) :=
  if coreNeighbors F v = t then 1 else 0

def groupNeighbors (F : Family p s q) (t : Nat) (v : Fin s) :=
  finiteSum (fun u => exteriorAdj F v u * weightGroup F t u)

private theorem split_weights (F : Family 3 s 2) (a b : Nat) (ha : 0<a) (hb : a<b)
    (kind : ∀ v, coreNeighbors F v=0 ∨ coreNeighbors F v=a ∨ coreNeighbors F v=b) (w : Fin s) :
    3*coreNeighbors F w + a*groupNeighbors F a w + b*groupNeighbors F b w = 12 := by
  have eq := exterior_neighbor_equation F w
  have entry (z : Fin s) : exteriorAdj F w z * coreNeighbors F z =
      a*(exteriorAdj F w z * weightGroup F a z)+b*(exteriorAdj F w z * weightGroup F b z) := by
    rcases kind z with h|h|h
    · simp [weightGroup,h, Nat.ne_of_lt ha, show (0:Nat) ≠ b by omega]
    · simp [weightGroup,h,Nat.ne_of_lt hb,Nat.mul_comm]
    · simp [weightGroup,h,Nat.ne_of_gt hb,Nat.mul_comm]
  have rows := sum_congr entry
  rw [sum_add,sum_scale,sum_scale] at rows
  change exteriorApply F (coreNeighbors F) w =
    a*groupNeighbors F a w + b*groupNeighbors F b w at rows
  rw [rows] at eq
  omega

private theorem reverse_empty (F : Family p s q) (a b : Nat)
    (no : ∀ v, coreNeighbors F v=b → groupNeighbors F a v=0)
    (w : Fin s) (hw : coreNeighbors F w=a) : groupNeighbors F b w=0 := by
  have eq (v : Fin s) : exteriorAdj F w v * weightGroup F b v = 0 := by
    by_cases h : coreNeighbors F v=b
    · have le := term_le (fun u => exteriorAdj F v u * weightGroup F a u) w
      change _ ≤ groupNeighbors F a v at le
      rw [no v h] at le
      have rev : exteriorAdj F w v = exteriorAdj F v w := congrArg Bool.toNat (F.symmetric (.inr w) (.inr v))
      simp [weightGroup,hw] at le
      simp [weightGroup,h,rev,le]
    · simp [weightGroup,h]
  change finiteSum _ = 0
  rw [sum_congr eq,sum_const,Nat.mul_zero]

private def markedAdj (F : Family p s q) (t : Nat) (u v : Fin s) :=
  if coreNeighbors F u=t ∧ coreNeighbors F v=t then F.adjacent (.inr u) (.inr v) else false

private theorem marked_symm (F : Family p s q) (t : Nat) (u v : Fin s) :
    markedAdj F t u v=markedAdj F t v u := by
  by_cases h : coreNeighbors F u=t ∧ coreNeighbors F v=t
  · simp only [markedAdj,if_pos h,if_pos (And.intro h.2 h.1)]
    exact F.symmetric _ _
  · have rev : ¬ (coreNeighbors F v=t ∧ coreNeighbors F u=t) := fun z => h ⟨z.2,z.1⟩
    simp only [markedAdj,if_neg h,if_neg rev]

private theorem marked_true (F : Family p s q) {t : Nat} {u v : Fin s}
    (h : markedAdj F t u v=true) :
    coreNeighbors F u=t ∧ coreNeighbors F v=t ∧ F.adjacent (.inr u) (.inr v)=true := by
  unfold markedAdj at h
  split at h <;> simp_all

private theorem marked_degree (F : Family p s q) (t d : Nat)
    (reg : ∀ u, coreNeighbors F u=t → groupNeighbors F t u=d) (u : Fin s) :
    finiteSum (fun v => (markedAdj F t u v).toNat) = d*weightGroup F t u := by
  by_cases h : coreNeighbors F u=t
  · have entry (v : Fin s) : (markedAdj F t u v).toNat = exteriorAdj F u v * weightGroup F t v := by
      by_cases hv : coreNeighbors F v=t <;> simp [markedAdj,exteriorAdj,weightGroup,h,hv]
    rw [sum_congr entry]
    change groupNeighbors F t u = _
    simp [reg u h,weightGroup,h]
  · simp [markedAdj,h,weightGroup,sum_const]

/-- A two-walk count inside a positive size, regular weight class of the exterior graph. -/
theorem regular_weight_count (F : Family p s q) (t d : Nat)
    (reg : ∀ u, coreNeighbors F u=t → groupNeighbors F t u=d)
    (w : Fin s) (hw : coreNeighbors F w=t) :
    d*d+1 ≤ finiteSum (weightGroup F t)+d := by
  let g := markedAdj F t
  let walk (u v : Fin s) := finiteSum (fun z => (g u z).toNat*(g z v).toNat)
  have sym (u v : Fin s) : g u v=g v u := marked_symm F t u v
  have sf : HostCubic.SquareFree (fun u v => g u v=true) := by
    intro u v x y ne ux vx uy vy
    have h := F.squareFree (.inr u) (.inr v) (.inr x) (.inr y) (by simpa using ne)
      (marked_true F ux).2.2 (marked_true F vx).2.2 (marked_true F uy).2.2 (marked_true F vy).2.2
    exact Sum.inr.inj h
  have weight_one : weightGroup F t w=1 := by simp [weightGroup,hw]
  have dw : finiteSum (fun z => (g w z).toNat)=d := by simpa [weight_one] using marked_degree F t d reg w
  have localBound (v : Fin s) : walk w v + (if v=w then 1 else 0) ≤
      weightGroup F t v + d*(if v=w then 1 else 0) := by
    by_cases h : v=w
    · subst v
      have entry (z : Fin s) : (g w z).toNat*(g z w).toNat=(g w z).toNat := by
        rw [sym z w]; cases g w z <;> decide
      have id : walk w w=d := (sum_congr entry).trans dw
      simp [id,weight_one,Nat.add_comm]
    · by_cases hc : ∃ z, g w z=true ∧ g v z=true
      · obtain ⟨z,uz,vz⟩ := hc
        have eq := sum_congr (through_unique g sym sf (Ne.symm h) uz vz)
        have one : walk w v=1 := eq.trans (sum_delta z)
        have hv := (marked_true F vz).1
        simp [one,h,weightGroup,hv]
      · have term (z : Fin s) : (g w z).toNat*(g z v).toNat = 0 := by
          rw [sym z v]
          by_cases hz : g w z=true
          · have hv : g v z=false := Bool.eq_false_iff.mpr (fun e => hc ⟨z,hz,e⟩)
            simp [hv]
          · simp [Bool.eq_false_iff.mpr hz]
        have hzero : walk w v=0 := by change finiteSum _=0; rw [sum_congr term,sum_const,Nat.mul_zero]
        simp [h,hzero]
  have upper := sum_mono localBound
  rw [sum_add,sum_add,sum_scale,sum_delta,Nat.mul_one] at upper
  have total : finiteSum (walk w) = d*d := by
    change finiteSum (fun v => finiteSum (fun z => (g w z).toNat*(g z v).toNat)) = _
    rw [sum_swap]
    have point (z : Fin s) : finiteSum (fun v => (g w z).toNat*(g z v).toNat) = d*(g w z).toNat := by
      rw [sum_scale,marked_degree F t d reg z]
      by_cases hz : g w z=true
      · have h := (marked_true F hz).2.1
        simp [hz,weightGroup,h]
      · simp [Bool.eq_false_iff.mpr hz]
    rw [sum_congr point,sum_scale,dw]
  rwa [total] at upper

private theorem class_nonempty (F : Family p s q) (t : Nat) (h : 0<finiteSum (weightGroup F t)) :
    ∃ w, coreNeighbors F w=t := by
  apply Classical.byContradiction
  intro hn
  have eq (w : Fin s) : weightGroup F t w=0 := by
    simp [weightGroup,show coreNeighbors F w ≠ t by intro e; exact hn ⟨w,e⟩]
  rw [sum_congr eq,sum_const,Nat.mul_zero] at h
  omega

/-- Neither exterior weight distribution of the triangular quotient can occur in a C4-free host. -/
theorem triangle_distributions_impossible (F : Family 3 s 2)
    (classes :
      ((∀ v, coreNeighbors F v=0 ∨ coreNeighbors F v=1 ∨ coreNeighbors F v=4) ∧
       finiteSum (weightGroup F 1)=12) ∨
      ((∀ v, coreNeighbors F v=0 ∨ coreNeighbors F v=2 ∨ coreNeighbors F v=3) ∧
       finiteSum (weightGroup F 2)=6)) : False := by
  rcases classes with ⟨kind,count⟩|⟨kind,count⟩
  · have rel := split_weights F 1 4 (by decide) (by decide) kind
    have zero (u : Fin s) (h : coreNeighbors F u=4) : groupNeighbors F 1 u=0 := by
      have := rel u; omega
    have reg (u : Fin s) (h : coreNeighbors F u=1) : groupNeighbors F 1 u=9 := by
      have := reverse_empty F 1 4 zero u h; have := rel u; omega
    obtain ⟨w,hw⟩ := class_nonempty F 1 (by omega)
    have := regular_weight_count F 1 9 reg w hw
    omega
  · have rel := split_weights F 2 3 (by decide) (by decide) kind
    have zero (u : Fin s) (h : coreNeighbors F u=3) : groupNeighbors F 2 u=0 := by
      have := rel u; omega
    have reg (u : Fin s) (h : coreNeighbors F u=2) : groupNeighbors F 2 u=3 := by
      have := reverse_empty F 2 3 zero u h; have := rel u; omega
    obtain ⟨w,hw⟩ := class_nonempty F 2 (by omega)
    have := regular_weight_count F 2 3 reg w hw
    omega

end Erdos552.ExteriorGraph
#print axioms Erdos552.ExteriorGraph.regular_weight_count
#print axioms Erdos552.ExteriorGraph.triangle_distributions_impossible
