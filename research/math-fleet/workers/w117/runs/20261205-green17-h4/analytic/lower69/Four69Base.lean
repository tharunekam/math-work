import Four69Numbers
import IntervalCounts

/-! Bind the four-block certificate to original red/blue arithmetic-progression avoidance. -/

namespace Green17Four69
open Green17Prefix204 Green17Prefix138

def Free (r : Nat → Bool) := ∀ a d : Nat, 0<d → a+2*d<69 →
  r a=true → r (a+d)=true → r (a+2*d)=true → False
def Hit (r : Nat → Bool) := ∀ a d : Nat, 0<d → a+16*d<69 →
  ∃ t : Nat, t<17 ∧ r (a+t*d)=true

private theorem disjoint {a d k t : Nat} (v : misses a d k=true) (inside : t<17) :
    a+t*d≠k := by
  intro e
  subst k
  have bound := Nat.mul_le_mul_right d (show t≤16 by omega)
  have m := Nat.add_mul_mod_self_right a t d
  simp only [misses,decide_eq_true_eq] at v
  omega

private theorem no_triple (r : Nat → Bool) (free : Free r) (a b c : Nat)
    (ab : a<b) (bound : c<69) (eqn : a+c=2*b) (x : r a=true) (y : r b=true)
    (z : r c=true) : False :=
  free a (b-a) (by omega) (by omega) x
    (by simpa only [show a+(b-a)=b by omega] using y)
    (by simpa only [show a+2*(b-a)=c by omega] using z)

theorem classify_of_verified (proof : Verified) (r : Nat → Bool) (free : Free r) (hit : Hit r)
    (cap : count r 0 69≤4) : ∃ t : Nat, 13≤t ∧ t≤16 ∧
      ∀ i : Nat, i<69 → (r i=true ↔ i=t ∨ i=t+17 ∨ i=t+22 ∨ i=t+39) := by
  have choose (a : Nat) (h : a+16<69) : ∃ i : Fin 17,r (a+i.val)=true := by
    obtain ⟨t,lt,bit⟩ := hit a 1 (by decide) (by omega)
    exact ⟨⟨t,lt⟩,by simpa using bit⟩
  obtain ⟨x,hx⟩ := choose 0 (by decide)
  obtain ⟨y,hy⟩ := choose 17 (by decide)
  obtain ⟨z,hz⟩ := choose 34 (by decide)
  obtain ⟨w,hw⟩ := choose 51 (by decide)
  simp only [Nat.zero_add] at hx
  have exactly (i : Nat) (pos : i<69) (rr : r i=true) :
      i=x.val ∨ i=17+y.val ∨ i=34+z.val ∨ i=51+w.val := by
    apply Classical.byContradiction
    intro other
    let pts := [x.val,17+y.val,34+z.val,51+w.val,i]
    have nd : pts.Nodup := by
      simp [pts,List.nodup_cons]
      repeat' apply And.intro
      all_goals omega
    have points : ∀ k ∈ pts,0≤k ∧ k<0+69 ∧ r k=true := by
      intro k mem
      simp only [pts,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with a|a|a|a|a <;> subst k <;>
        refine ⟨Nat.zero_le _,by omega,?_⟩ <;> assumption
    have too := count_of_original_points r 0 69 pts nd points
    change 5≤count r 0 69 at too
    omega
  rcases proof x y z w with good | bad | ⟨a,d,dp,bound,mx,my,mz,mw⟩
  · simp only [shape,decide_eq_true_eq] at good
    obtain ⟨lo,hi,yy,zz,ww⟩ := good
    refine ⟨x.val,lo,hi,?_⟩
    intro i pos
    constructor
    · intro rr
      have q := exactly i pos rr
      omega
    · intro e
      rcases e with eq|eq|eq|eq
      · rwa [eq]
      · rwa [show i=17+y.val by omega]
      · rwa [show i=34+z.val by omega]
      · rwa [show i=51+w.val by omega]
  · simp only [triple,decide_eq_true_eq] at bad
    rcases bad with h|h|h|h
    · exact False.elim (no_triple r free _ _ _ (by omega) (by omega) h hx hy hz)
    · exact False.elim (no_triple r free _ _ _ (by omega) (by omega) h hx hy hw)
    · exact False.elim (no_triple r free _ _ _ (by omega) (by omega) h hx hz hw)
    · exact False.elim (no_triple r free _ _ _ (by omega) (by omega) h hy hz hw)
  · obtain ⟨t,lt,bit⟩ := hit a d dp bound
    have short := Nat.mul_le_mul_right d (show t≤16 by omega)
    have q := exactly (a+t*d) (by omega) bit
    have e0 := disjoint mx lt
    have e1 := disjoint my lt
    have e2 := disjoint mz lt
    have e3 := disjoint mw lt
    omega

#print axioms classify_of_verified
end Green17Four69
