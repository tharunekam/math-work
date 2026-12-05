import SimpleCore
import AdaptiveRows
import Phantom
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.BigOperators

open Finset
namespace OMA.W115.SimplePart

def primesBelow (C : OMA.W115.SimplePart 65537) (l : ℕ) : Finset ℕ :=
  C.primes.filter (· < l)

structure State (C : OMA.W115.SimplePart 65537) (rs : List ℕ) (n d l : ℕ) : Prop where
  nodup : rs.Nodup
  rootset : rs.toFinset = roots (primesBelow C l)
  num : n = ∏ p ∈ primesBelow C l, (p+1)
  den : d = ∏ p ∈ primesBelow C l, p
end OMA.W115.SimplePart

namespace OMA.W115.SimplePart

theorem state_start (C : OMA.W115.SimplePart 65537) : State C [] 1 1 3 := by
  have he : primesBelow C 3 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hne⟩ := C.elementary p hs
    have := hpp.two_le
    omega
  constructor <;> simp [he,roots]

structure Fits (C : OMA.W115.SimplePart 65537) (w : W115Phantom.Window) : Prop where
  lower : w.loN * (∏ p ∈ C.primes, p) ≤ w.loD * (∏ p ∈ C.primes, (p+1))
  upper : w.hiD * (∏ p ∈ C.primes, (p+1)) ≤ w.hiN * (∏ p ∈ C.primes, p)
  belowTwo : (∏ p ∈ C.primes, (p+1)) < 2 * (∏ p ∈ C.primes, p)
  cap : ∀ P : Finset ℕ, P ⊆ C.primes → 0 < w.capTwo →
    ¬ 2^(w.capTwo+1) ∣ ∏ p ∈ P, (p+1)

theorem state_over {C : OMA.W115.SimplePart 65537} {rs : List ℕ} {n d l : ℕ}
    {w : W115Phantom.Window} (fit : Fits C w)
    (s : State C rs n d l) (bad : W115Phantom.badPrefix w n d = true) : False := by
  have hw := fit.belowTwo
  let P := primesBelow C l
  let T := C.primes \ P
  have hP : P ⊆ C.primes := Finset.filter_subset _ _
  have hd : (∏ q ∈ T, q) * d = ∏ q ∈ C.primes, q := by
    rw [s.den]
    exact Finset.prod_sdiff hP
  have hn : (∏ q ∈ T, (q+1)) * n = ∏ q ∈ C.primes, (q+1) := by
    rw [s.num]
    exact Finset.prod_sdiff hP
  have hT : (∏ q ∈ T, q) ≤ ∏ q ∈ T, (q+1) :=
    Finset.prod_le_prod' fun q _ => Nat.le_succ q
  have casesBad : 2*d ≤ n ∨ w.hiN*d < w.hiD*n ∨
      (0 < w.capTwo ∧ 2^(w.capTwo+1) ∣ n) := of_decide_eq_true bad
  rcases casesBad with h | h | ⟨cap,hdvd⟩
  · apply (Nat.not_le_of_lt hw)
    rw [← hd, ← hn]
    calc
      2 * ((∏ q ∈ T, q) * d) = (∏ q ∈ T, q) * (2*d) := by ring
      _ ≤ _ := Nat.mul_le_mul hT h
  · apply (Nat.not_lt_of_ge fit.upper)
    have pos : 0 < ∏ q ∈ T, q :=
      Finset.prod_pos (fun q hq => (C.elementary q (Finset.mem_sdiff.mp hq).1).1.pos)
    rw [← hd, ← hn]
    calc
      w.hiN * ((∏ q ∈ T, q) * d) = (∏ q ∈ T, q) * (w.hiN*d) := by ring
      _ < (∏ q ∈ T, q) * (w.hiD*n) := Nat.mul_lt_mul_of_pos_left h pos
      _ ≤ (∏ q ∈ T, (q+1)) * (w.hiD*n) := Nat.mul_le_mul_right _ hT
      _ = _ := by ring
  · exact fit.cap P hP cap (s.num ▸ hdvd)

theorem prefix_stable {C : OMA.W115.SimplePart 65537} {l h : ℕ}
    (hlh : l ≤ h) (hgap : ∀ q ∈ C.primes, l ≤ q → q < h → False) :
    primesBelow C l = primesBelow C h := by
  ext q
  simp only [primesBelow, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hlt⟩
    exact ⟨hq, by omega⟩
  · rintro ⟨hq, hlt⟩
    refine ⟨hq, ?_⟩
    by_contra! hge
    exact hgap q hq hge hlt

theorem state_stable {C : OMA.W115.SimplePart 65537} {rs n d l h}
    (s : State C rs n d l) (heq : primesBelow C l = primesBelow C h) : State C rs n d h :=
  ⟨s.nodup, heq ▸ s.rootset, heq ▸ s.num, heq ▸ s.den⟩

theorem state_take {C : OMA.W115.SimplePart 65537} {rs n d l}
    (s : State C rs n d l) (hl : l ∈ C.primes) :
    State C (W115Phantom.takeRoots rs l) (n*(l+1)) (d*l) (l+1) := by
  have fresh : l ∉ primesBelow C l := by simp [primesBelow]
  have next : primesBelow C (l+1) = insert l (primesBelow C l) := by
    ext q
    simp only [primesBelow, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hn⟩
      by_cases he : q = l
      · exact Or.inl he
      · exact Or.inr ⟨hq, by omega⟩
    · rintro (rfl | ⟨hq,hle⟩)
      · exact ⟨hl,by omega⟩
      · exact ⟨hq,by omega⟩
  have spec : ∀ q, q ∈ primesBelow C l ↔ q ∈ C.primes ∧ q < l :=
    fun _ => Finset.mem_filter
  have noRoot : l ∉ rs := by
    intro hr
    have hm : l ∈ rs.toFinset := List.mem_toFinset.mpr hr
    rw [s.rootset] at hm
    exact fresh (Finset.mem_filter.mp hm).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply List.nodup_append_comm.mpr
    simp [List.nodup_cons,noRoot,s.nodup.filter]
  · rw [next, C.roots_insert hl (primesBelow C l) spec, C.children_eq_roots hl (primesBelow C l) spec]
    ext q
    simp only [W115Phantom.takeRoots, List.mem_toFinset, List.mem_append, List.mem_filter,
      decide_eq_true_eq, List.mem_singleton, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter]
    have hm : q ∈ rs ↔ q ∈ roots (primesBelow C l) := by
      rw [← s.rootset, List.mem_toFinset]
    rw [hm]
    have hdv : (l+1) % q ≠ 0 ↔ ¬q ∣ l+1 := not_congr Nat.dvd_iff_mod_eq_zero.symm
    rw [hdv]
    tauto
  · rw [next, Finset.prod_insert fresh, s.num, Nat.mul_comm]
  · rw [next, Finset.prod_insert fresh, s.den, Nat.mul_comm]

theorem state_step {C : OMA.W115.SimplePart 65537} {rs n d l}
    (s : State C rs n d l) :
    State C (W115Phantom.takeRoots rs l) (n*(l+1)) (d*l) (l+1) ∨ State C rs n d (l+1) := by
  by_cases hl : l ∈ C.primes
  · exact Or.inl (state_take s hl)
  · right
    apply state_stable s
    apply prefix_stable (by omega)
    intro q hq hlo hhi
    exact hl ((show q = l by omega) ▸ hq)

theorem prod_mem_subproducts (rs : List ℕ) (D : Finset ℕ) (hD : D ⊆ rs.toFinset) :
    (∏ q ∈ D, q) ∈ W115Phantom.subproducts rs := by
  induction rs generalizing D with
  | nil =>
    have : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q h => by simpa using hD h)
    simp [this,W115Phantom.subproducts]
  | cons r rest ih =>
    by_cases hr : r ∈ D
    · have hsub : D.erase r ⊆ rest.toFinset := by
        intro q hq
        have hrst := hD (Finset.mem_of_mem_erase hq)
        simp only [List.toFinset_cons, Finset.mem_insert] at hrst
        exact hrst.resolve_left (Finset.ne_of_mem_erase hq)
      rw [← Finset.mul_prod_erase D (fun q => q) hr]
      exact List.mem_append_right _ (List.mem_map_of_mem (ih _ hsub))
    · have hsub : D ⊆ rest.toFinset := by
        intro q hq
        have hrst := hD hq
        simp only [List.toFinset_cons, Finset.mem_insert] at hrst
        exact hrst.resolve_left (fun he => hr (he ▸ hq))
      exact List.mem_append_left _ (ih _ hsub)

theorem state_next {C : OMA.W115.SimplePart 65537} {rs n d l h}
    (s : State C rs n d l) (hlh : l ≤ h) :
    State C rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ W115Phantom.z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ W115Phantom.subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*W115Phantom.z^j*d0 ∧
      State C (W115Phantom.takeRoots rs y) (n*(y+1)) (d*y) (y+1) := by
  classical
  by_cases hp : ∃ y, y ∈ C.primes ∧ l ≤ y ∧ y < h
  · right
    let y := Nat.find hp
    obtain ⟨hy, hlo, hhi⟩ := Nat.find_spec hp
    have same : primesBelow C l = primesBelow C y := by
      apply prefix_stable hlo
      intro q hq lo hi
      exact (Nat.find_min hp hi) ⟨hq,lo,hi.trans hhi⟩
    have children_sub : children 65537 y ⊆ rs.toFinset := by
      rw [s.rootset, same, C.children_eq_roots hy (primesBelow C y) (fun _ => Finset.mem_filter)]
      exact Finset.filter_subset _ _
    obtain ⟨bpos, eqn⟩ := C.factor_children (by decide) hy
    refine ⟨y,_,_,_,(C.elementary y hy).1,fun eq => C.disjoint (Eq.mp (congrArg (fun t : ℕ => t ∈ C.primes) eq) hy),hlo,hhi,
      prod_mem_subproducts rs _ children_sub,?_,bpos,eqn,state_take (state_stable s same) hy⟩
    exact Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun q hq =>
      (C.elementary q (C.child_spec hy hq).1).1.ne_zero
  · left
    exact state_stable s (prefix_stable hlh (fun q hq lo hi => hp ⟨q,hq,lo,hi⟩))


theorem state_advance {C : OMA.W115.SimplePart 65537} {rs n d l h}
    (s : State C rs n d l) (hlh : l ≤ h) :
    State C rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ W115Phantom.z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ W115Phantom.subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*W115Phantom.z^j*d0 := by
  rcases state_next s hlh with stop | ⟨y,b,j,d0,hp,hz,lo,hi,mem,pos,bp,shape,_⟩
  · exact Or.inl stop
  · exact Or.inr ⟨y,b,j,d0,hp,hz,lo,hi,mem,pos,bp,shape⟩

end OMA.W115.SimplePart
namespace Phantom65537

private def h (p : ℕ) : ℚ := (p+1:ℚ)/(p-1:ℚ)
private def g (p : ℕ) : ℚ := (p:ℚ)/(p-1:ℚ)

private theorem h_pos {x : ℕ} (hx : 1 < x) : 0 < h x := by
  have hx' : (1 : ℚ) < x := by exact_mod_cast hx
  exact div_pos (by linarith) (by linarith)

private theorem g_one {x : ℕ} (hx : 1 < x) : 1 ≤ g x := by
  have hx' : (1 : ℚ) < x := by exact_mod_cast hx
  apply (le_div_iff₀ (by linarith : 0 < (x:ℚ)-1)).2
  linarith

/-- Every internal vertex charges one distinct child. The prime growth
condition gives a rational upper bound for all the remaining vertices. -/
theorem forest_ratio_bound (vertices internal : Finset ℕ)
    (sub : internal ⊆ vertices) (child : ℕ → ℕ)
    (mem : ∀ x ∈ internal, child x ∈ vertices)
    (unique : Set.InjOn child (↑internal : Set ℕ))
    (large : ∀ x ∈ vertices, 1 < x)
    (grow : ∀ x ∈ internal, 2 * child x ≤ x+1) :
    ∏ x ∈ vertices, (1+1/(x:ℚ)) ≤
      ∏ x ∈ vertices \ internal, ((x+1:ℚ)/(x-1:ℚ)) := by
  classical
  change _ ≤ ∏ x ∈ vertices \ internal, h x
  have split : ∀ x ∈ vertices, (1+1/(x:ℚ)) = h x / g x := by
    intro x hx
    have hx' : (1 : ℚ) < x := by exact_mod_cast large x hx
    have ha : (x:ℚ) ≠ 0 := by linarith
    have hb : (x:ℚ)-1 ≠ 0 := by linarith
    dsimp [h, g]
    field_simp
  have step (x : ℕ) (hx : x ∈ internal) : h x ≤ g (child x) := by
    have hx' : (1:ℚ) < x := by exact_mod_cast large x (sub hx)
    have hy' : (1:ℚ) < child x := by exact_mod_cast large _ (mem _ hx)
    have rel : (2:ℚ)*child x ≤ (x:ℚ)+1 := by exact_mod_cast grow _ hx
    apply (div_le_div_iff₀ (by linarith : 0 < (x:ℚ)-1)
      (by linarith : 0 < (child x:ℚ)-1)).2
    nlinarith
  have img : internal.image child ⊆ vertices := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem _ hx
  have charge : ∏ x ∈ internal, h x ≤ ∏ x ∈ vertices, g x := by
    calc
      _ ≤ ∏ x ∈ internal, g (child x) :=
        prod_le_prod (fun x hx => (h_pos (large x (sub hx))).le) step
      _ = ∏ y ∈ internal.image child, g y := (prod_image unique).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le img
        (fun x hx => le_trans (by decide) (g_one (large x (img hx))))
        (fun x hx _ => g_one (large x hx))
  rw [prod_congr rfl split, prod_div_distrib,
    div_le_iff₀ (prod_pos fun x hx => lt_of_lt_of_le (by decide) (g_one (large x hx)))]
  calc
    _ = (∏ x ∈ vertices \ internal, h x) * ∏ x ∈ internal, h x :=
      (prod_sdiff sub).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left charge
      (prod_nonneg fun x hx => (h_pos (large x (mem_sdiff.mp hx).1)).le)

end Phantom65537

open scoped BigOperators

namespace Phantom65537

/-- The denominator of the product of the bottom weights is bounded below by
one minus the sum of their individual losses. -/
theorem product_losses {ι : Type*} (s : Finset ι) (u : ι → ℚ)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₁ := hu a (Finset.mem_insert_self a s)
    have h₂ := fun i (hi : i ∈ s) => hu i (Finset.mem_insert_of_mem hi)
    have hs : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i hi => (h₂ i hi).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      _ ≤ (1 - u a) * (1 - ∑ i ∈ s, u i) := by
        nlinarith [mul_nonneg h₁.1 hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih h₂) (sub_nonneg.mpr h₁.2)

/-- One ordinary bottom uses a distinct prefix root and loses at most 2/M. -/
theorem ordinary_loss {M q : ℚ} (hM : 0 < M) (hq : M < q) :
    2 / (q+1) ≤ 2/M := by
  apply (div_le_div_iff₀ (by linarith) hM).2
  linarith

end Phantom65537
namespace OMA.W115.SimplePart

def internals (z : ℕ) (X : Finset ℕ) : Finset ℕ :=
  X.filter fun x => ((children z x) ∩ X).Nonempty

def bottoms (z : ℕ) (X : Finset ℕ) : Finset ℕ := X \ internals z X

def charged (z : ℕ) (X : Finset ℕ) : Finset ℕ :=
  (bottoms z X).filter fun x => (children z x).Nonempty

private def pick (s : Finset ℕ) : ℕ := if h : s.Nonempty then s.min' h else 0

private theorem pick_mem {s : Finset ℕ} (hs : s.Nonempty) : pick s ∈ s := by
  simpa only [pick, dif_pos hs] using s.min'_mem hs

private theorem child_inj {z : ℕ} (C : OMA.W115.SimplePart z) {S : Finset ℕ}
    (sub : S ⊆ C.primes) (f : ℕ → ℕ) (choice : ∀ x ∈ S, f x ∈ children z x) :
    Set.InjOn f (↑S : Set ℕ) := by
  intro x hx y hy he
  have a := C.child_spec (sub hx) (choice x hx)
  have b := C.child_spec (sub hy) (choice y hy)
  have hq := C.elementary (f x) a.1
  have hqz : f x ≠ z := by
    intro eq
    exact C.disjoint (eq ▸ a.1)
  exact C.unique_parent hq.1 hq.2 hqz (sub hx) (sub hy) a.2.2.1 (he ▸ b.2.2.1)

theorem remainder_product {z : ℕ} (C : OMA.W115.SimplePart z) (X : Finset ℕ)
    (sub : X ⊆ C.primes) :
    ∏ x ∈ X, (1+1/(x:ℚ)) ≤ ∏ x ∈ bottoms z X, ((x+1:ℚ)/(x-1:ℚ)) := by
  let f := fun x => pick ((children z x) ∩ X)
  have hi : internals z X ⊆ X := filter_subset _ _
  have choice (x : ℕ) (hx : x ∈ internals z X) : f x ∈ children z x ∩ X :=
    pick_mem (mem_filter.mp hx).2
  apply Phantom65537.forest_ratio_bound X (internals z X) hi f
  · exact fun x hx => (mem_inter.mp (choice x hx)).2
  · exact C.child_inj (hi.trans sub) f (fun x hx => (mem_inter.mp (choice x hx)).1)
  · exact fun x hx => (C.elementary _ (sub hx)).1.one_lt
  · intro x hx
    have a := C.child_spec (sub (hi hx)) (mem_inter.mp (choice x hx)).1
    have q := C.elementary (f x) a.1
    have p := C.elementary x (sub (hi hx))
    exact OMA.W115.two_mul_le q.1 q.2 p.1 p.2 a.2.2.1

/-- Each bottom with a simple child occupies a different root of the prefix. -/
theorem charged_card {z : ℕ} (C : OMA.W115.SimplePart z) (P : Finset ℕ)
    (hp : P ⊆ C.primes) : (charged z (C.primes \ P)).card ≤ (roots P).card := by
  let X := C.primes \ P
  let S := charged z X
  have parts (x : ℕ) (hx : x ∈ S) : x ∈ X ∧ x ∉ internals z X ∧ (children z x).Nonempty := by
    obtain ⟨hb, hn⟩ := mem_filter.mp hx
    exact ⟨(mem_sdiff.mp hb).1,(mem_sdiff.mp hb).2,hn⟩
  have ss : S ⊆ C.primes := fun x hx => (mem_sdiff.mp (parts _ hx).1).1
  let f := fun x => pick (children z x)
  have choice (x : ℕ) (hx : x ∈ S) : f x ∈ children z x := pick_mem (parts _ hx).2.2
  apply card_le_card_of_injOn f _ (C.child_inj ss f choice)
  intro x hx
  have hx' := parts x hx
  have a := C.child_spec (ss hx) (choice x hx)
  have hfP : f x ∈ P := by
    by_contra h
    exact hx'.2.1 (mem_filter.mpr ⟨hx'.1, ⟨f x, mem_inter.mpr ⟨choice x hx,
      mem_sdiff.mpr ⟨a.1,h⟩⟩⟩⟩)
  apply mem_filter.mpr
  refine ⟨hfP, ?_⟩
  intro t ht hd
  have q := C.elementary (f x) a.1
  have qz : f x ≠ z := by
    intro e
    exact C.disjoint (by simpa only [← e] using a.1)
  have xt := C.unique_parent q.1 q.2 qz (ss hx) (hp ht) a.2.2.1 hd
  exact (mem_sdiff.mp hx'.1).2 (xt ▸ ht)

theorem phantom_shape {z : ℕ} (C : OMA.W115.SimplePart z) (hz : z ≠ 2)
    {X : Finset ℕ} (sub : X ⊆ C.primes) {x : ℕ}
    (hx : x ∈ bottoms z X \ charged z X) :
    1 ≤ (x+1).factorization 2 ∧
    x+1 = 2^(x+1).factorization 2 * z^(x+1).factorization z := by
  obtain ⟨hb,hu⟩ := mem_sdiff.mp hx
  have hempty : children z x = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro hy
    exact hu (mem_filter.mpr ⟨hb, hy⟩)
  simpa [hempty] using C.factor_children hz (sub (mem_sdiff.mp hb).1)

end OMA.W115.SimplePart

open Finset

namespace OMA.W115.SimplePart

theorem remainder_of_phantom_bound (C : OMA.W115.SimplePart 65537) (t : ℕ) (P : Finset ℕ)
    (hp : P ⊆ C.primes) (M : ℚ) (hm : 0 < M)
    (above : ∀x ∈ C.primes \ P, M < (x:ℚ))
    (hk : 2*((roots P).card:ℚ)+(4*(t:ℚ)+12) < M)
    (hphantom : ∑ x ∈ bottoms 65537 (C.primes \ P) \ charged 65537 (C.primes \ P),
      2/((x:ℚ)+1) ≤ (4*(t:ℚ)+12)/M) :
    ∏ x ∈ C.primes \ P, (1+1/(x:ℚ)) ≤ M/(M-(2*((roots P).card:ℚ)+(4*(t:ℚ)+12))) := by
  let X := C.primes \ P
  let B := bottoms 65537 X
  let A := charged 65537 X
  let K : ℚ := 2*((roots P).card:ℚ)+(4*(t:ℚ)+12)
  let loss := fun (x : ℕ) => 2/((x:ℚ)+1)
  have ab : A ⊆ B := filter_subset _ _
  have bx : B ⊆ X := sdiff_subset
  have xs : X ⊆ C.primes := sdiff_subset
  have xgt (x : ℕ) (hx : x ∈ B) : (1:ℚ) < x := by
    exact_mod_cast (C.elementary x (xs (bx hx))).1.one_lt
  have hcard : (A.card:ℚ) ≤ (roots P).card := by exact_mod_cast C.charged_card P hp
  have a_sum : ∑ x ∈ A, loss x ≤ 2*((roots P).card:ℚ)/M := by
    calc
      _ ≤ ∑ _x ∈ A, 2/M := sum_le_sum fun x hx =>
        Phantom65537.ordinary_loss hm (above x (bx (ab hx)))
      _ = (A.card:ℚ)*(2/M) := by simp
      _ ≤ (roots P).card*(2/M) := mul_le_mul_of_nonneg_right hcard (div_nonneg (by decide) hm.le)
      _ = _ := by ring
  have bound : ∑ x ∈ B, loss x ≤ K/M := by
    have hsplit := sum_sdiff (f := loss) ab
    change ∑ x ∈ B \ A, loss x ≤ (4*(t:ℚ)+12)/M at hphantom
    rw [←hsplit]
    calc
      _ ≤ (4*(t:ℚ)+12)/M + 2*((roots P).card:ℚ)/M := add_le_add hphantom a_sum
      _ = _ := by dsimp [K]; ring
  have hu (x : ℕ) (hx : x ∈ B) : 0 ≤ loss x ∧ loss x ≤ 1 := by
    have hx' := xgt x hx
    have hpos : 0 < (x:ℚ)+1 := by linarith
    exact ⟨div_nonneg (by decide) hpos.le, (div_le_iff₀ hpos).mpr (by linarith)⟩
  have lower : 1-K/M ≤ ∏ x ∈ B, (1-loss x) :=
    (sub_le_sub_left bound 1).trans (Phantom65537.product_losses B loss hu)
  have hsafe : 0 < 1-K/M := sub_pos.mpr ((div_lt_iff₀ hm).mpr (by simpa using hk))
  have convert (x : ℕ) (hx : x ∈ B) : ((x+1:ℚ)/(x-1:ℚ)) = (1-loss x)⁻¹ := by
    have hx' := xgt x hx
    have h1 : (x:ℚ)-1 ≠ 0 := by linarith
    have h2 : (x:ℚ)+1 ≠ 0 := by linarith
    dsimp only [loss]
    have eqn : 1-(2:ℚ)/((x:ℚ)+1) = ((x:ℚ)-1)/((x:ℚ)+1) := by
      field_simp
      ring
    rw [eqn, inv_div]
  calc
    _ ≤ ∏ x ∈ B, ((x+1:ℚ)/(x-1:ℚ)) := C.remainder_product X xs
    _ = (∏ x ∈ B, (1-loss x))⁻¹ := by rw [prod_congr rfl convert, prod_inv_distrib]
    _ ≤ (1-K/M)⁻¹ := inv_anti₀ hsafe lower
    _ = M/(M-K) := by
      have eqn : 1-K/M = (M-K)/M := by rw [sub_div,div_self hm.ne']
      rw [eqn,inv_div]

/-- Uniform bound for every continuation of the current prime prefix. -/
theorem remainder_bound (C : OMA.W115.SimplePart 65537) (t : ℕ) (P : Finset ℕ)
    (hp : P ⊆ C.primes) (M : ℚ) (hm : 0 < M) (hz : 2*M ≤ (65537:ℚ)^(t+2))
    (above : ∀x ∈ C.primes \ P, M < (x:ℚ)) (hk : 2*((roots P).card:ℚ)+(4*(t:ℚ)+12) < M) :
    ∏ x ∈ C.primes \ P, (1+1/(x:ℚ)) ≤ M/(M-(2*((roots P).card:ℚ)+(4*(t:ℚ)+12))) := by
  apply C.remainder_of_phantom_bound t P hp M hm above hk
  let X := C.primes \ P
  let F := bottoms 65537 X \ charged 65537 X
  have fx : F ⊆ X := fun x h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have shape (x : ℕ) (hx : x ∈ F) := C.phantom_shape (by decide) (X := X)
    (show X ⊆ C.primes from sdiff_subset) hx
  apply Phantom65537.phantom_rows F
    (fun x => (x+1).factorization 2) (fun x => (x+1).factorization 65537)
    hm (by norm_num : (2:ℚ) ≤ 65537) t hz
  · intro x hx
    have := above x (fx hx)
    linarith
  · intro x hx
    exact_mod_cast (shape x hx).2
  · exact fun x hx => (shape x hx).1

end OMA.W115.SimplePart
namespace OMA.W115.SimplePart

private theorem ratio_mul_den (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) :
    (∏ p ∈ S, (1 + 1 / (p : ℚ))) * ((∏ p ∈ S, p : ℕ) : ℚ) =
    ((∏ p ∈ S, (p+1) : ℕ) : ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
    have hA := hS a (Finset.mem_insert_self a s)
    have h0 : (a : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
    have h1 : (1+1/(a:ℚ)) * a = a + 1 := by field_simp
    simp only [Finset.prod_insert ha, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ = ((1 + 1/(a:ℚ)) * a) * ((∏ p ∈ s, (1 + 1/(p:ℚ))) * ((∏ p ∈ s, p : ℕ) : ℚ)) := by ring
      _ = _ := by rw [h1, h]

/-- Consumes the forest bound in the exact units used by the finite checker's tail nodes. -/
theorem state_tail {C : OMA.W115.SimplePart 65537}
    {w : W115Phantom.Window} (fit : Fits C w)
    {rs : List ℕ} {n d l : ℕ} (s : State C rs n d l)
    (ok : W115Phantom.tailOK w rs n d l = true) : False := by
  let P := primesBelow C l
  let X := C.primes \ P
  let M := l - 1
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp ok
  let k := 2 * rs.length + (4*t+12)
  have ok' : k < M ∧ 2*M ≤ 65537^(t+2) ∧ n*M*w.loD < d*(M-k)*w.loN :=
    of_decide_eq_true ht
  have hroots : (roots P).card = rs.length := by
    rw [← s.rootset]
    exact List.toFinset_card_of_nodup s.nodup
  have kq : 2 * ((roots P).card : ℚ)+(4*(t:ℚ)+12) = (k:ℚ) := by rw [hroots]; norm_cast
  have hm : 0 < M := by omega
  have hx : ∀ x ∈ X, (M:ℚ) < (x:ℚ) := by
    intro x hx
    obtain ⟨hs, hh⟩ := Finset.mem_sdiff.mp hx
    have hxl : l ≤ x := by
      by_contra! h
      exact hh (Finset.mem_filter.mpr ⟨hs,h⟩)
    have : M < x := by dsimp [M] at *; omega
    exact_mod_cast this
  have hP : P ⊆ C.primes := Finset.filter_subset _ _
  have hR := C.remainder_bound t P hP (M:ℚ) (by exact_mod_cast hm)
    (by exact_mod_cast ok'.2.1) hx (by rw [kq]; exact_mod_cast ok'.1)
  rw [kq] at hR
  have hdiff : 0 < (M:ℚ) - (k:ℚ) := sub_pos.mpr (by exact_mod_cast ok'.1)
  have hR' := (le_div_iff₀ hdiff).mp hR
  let N := ∏ p ∈ X, (p+1)
  let D := ∏ p ∈ X, p
  have hXp : ∀ p ∈ X, 0 < p := by
    intro p hp
    exact (C.elementary p (Finset.mem_sdiff.mp hp).1).1.pos
  have hD : 0 < D := Finset.prod_pos hXp
  have hDq : 0 < (D : ℚ) := by exact_mod_cast hD
  have htrans : (N:ℚ) * ((M:ℚ)-(k:ℚ)) ≤ (D:ℚ)*M := by
    have he : (∏ p ∈ X, (1+1/(p:ℚ))) * (D:ℚ) = (N:ℚ) := ratio_mul_den X hXp
    change (∏ p ∈ X, (1+1/(p:ℚ))) * ((M:ℚ) - (k:ℚ)) ≤ (M:ℚ) at hR'
    rw [← he]
    calc
      _ = ((∏ p ∈ X, (1+1/(p:ℚ))) * ((M:ℚ) - (k:ℚ))) * D := by ring
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hR' hDq.le
  have hdiffNat : (N * (M-k) : ℕ) ≤ D*M := by
    exact_mod_cast (show (N:ℚ) * ((M-k:ℕ):ℚ) ≤ (D:ℚ)*M from by rwa [Nat.cast_sub ok'.1.le])
  have hden : D*d = ∏ p ∈ C.primes, p := by rw [s.den]; exact Finset.prod_sdiff hP
  have hnum : N*n = ∏ p ∈ C.primes, (p+1) := by rw [s.num]; exact Finset.prod_sdiff hP
  have hw := fit.lower
  rw [← hden, ← hnum] at hw
  have a := Nat.mul_le_mul_right (M-k) hw
  have b := Nat.mul_le_mul_right (w.loD*n) hdiffNat
  have c := Nat.mul_lt_mul_of_pos_right ok'.2.2 hD
  nlinarith only [a,b,c]

end OMA.W115.SimplePart

namespace OMA.W115.SimplePart

theorem complete_model (C : OMA.W115.SimplePart 65537) {w : W115Phantom.Window}
    (fit : Fits C w) : W115Phantom.Model w (State C) where
  abundantPrefix := state_over fit
  tail := state_tail fit
  step := state_step
  advance := state_advance
  next := state_next

end OMA.W115.SimplePart

#print axioms OMA.W115.SimplePart.complete_model
