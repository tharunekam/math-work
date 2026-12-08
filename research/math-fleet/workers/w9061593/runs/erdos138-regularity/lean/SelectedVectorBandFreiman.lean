import CubicInverseCore

open scoped BigOperators Pointwise
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

open OMA.AP4Counting

variable {G V K : Type*} [AddCommGroup G] [AddCommGroup V] [AddCommGroup K]
  [DecidableEq G] [DecidableEq V] [DecidableEq K]

omit [DecidableEq G] [DecidableEq V] [DecidableEq K] in
private theorem sum_of_centered_outputs (l : V →+ K) (b : K) (s : Multiset (G × V)) :
    (s.map (fun x => l x.2-b)).sum=l s.sum.2-s.card • b := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,ih,Prod.snd_add,map_add,succ_nsmul]
    abel

/-- Every balanced input relation on the band-selected *original vertices*
has balanced vector outputs. The graph need not be single-valued beforehand. -/
theorem separated_actual_band_sums {q : ℕ} (C S : Finset (G × V)) (sub : S ⊆ C)
    (l : V →+ K) (b : K) (Q : Finset K)
    (band : ∀ x ∈ S, l x.2-b ∈ Q)
    (separate : ∀ v ∈ horizontalFiber (q • C - q • C) 0, l v ∈ q • Q-q • Q → v=0)
    (s t : Multiset (G × V)) (ss : ∀ x ∈ s, x ∈ S) (ts : ∀ x ∈ t, x ∈ S)
    (sc : s.card=q) (tc : t.card=q) (equal : s.sum.1=t.sum.1) :
    s.sum.2=t.sum.2 := by
  have member (u : Multiset (G × V)) (inc : ∀ x ∈ u, x ∈ S) (qc : u.card=q) : u.sum ∈ q • C := by
    simpa only [qc] using multiset_sum_mem_nsmul C u (fun x hx => sub (inc x hx))
  have raw : (0,s.sum.2-t.sum.2) ∈ q • C-q • C := by
    apply Finset.mem_sub.mpr
    exact ⟨s.sum,member s ss sc,t.sum,member t ts tc,
      Prod.ext (by change s.sum.1-t.sum.1=0; rw [equal,sub_self]) rfl⟩
  have image (u : Multiset (G × V)) (inc : ∀ x ∈ u, x ∈ S) (qc : u.card=q) :
      l u.sum.2-q • b ∈ q • Q := by
    let g (x : G × V) := l x.2-b
    have all (y : K) (hy : y ∈ u.map g) : y ∈ Q := by
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
      exact band x (inc x hx)
    have h := multiset_sum_mem_nsmul Q (u.map g) all
    simpa only [g,Multiset.card_map,sum_of_centered_outputs,qc] using h
  apply sub_eq_zero.mp
  apply separate _ ((mem_horizontalFiber _ _ _).mpr raw)
  exact mem_sub.mpr ⟨_,image s ss sc,_,image t ts tc,by rw [map_sub]; abel⟩

/-- Padding with genuine repetitions gives actual single-valuedness even on
a one-element selected set and without assumptions on the group exponent. -/
theorem separated_actual_band_projection {n : ℕ} (C S : Finset (G × V)) (sub : S ⊆ C)
    (l : V →+ K) (b : K) (Q : Finset K) (band : ∀ x ∈ S, l x.2-b ∈ Q)
    (sep : ∀ v ∈ horizontalFiber ((n+1) • C-(n+1) • C) 0,
      l v ∈ (n+1) • Q-(n+1) • Q → v=0) :
    Set.InjOn Prod.fst (S : Set (G × V)) := by
  intro x hx y hy eq
  let fill := Multiset.replicate n x
  have fillSub (a : G × V) (ha : a ∈ fill) : a ∈ S := by
    rw [Multiset.eq_of_mem_replicate ha]
    exact hx
  have inside (a : G × V) (ha : a ∈ S) (z : G × V) (hz : z ∈ a ::ₘ fill) : z ∈ S := by
    rcases Multiset.mem_cons.mp hz with rfl | rest
    · exact ha
    · exact fillSub _ rest
  have agree := separated_actual_band_sums C S sub l b Q band sep
    (x ::ₘ fill) (y ::ₘ fill) (inside x hx) (inside y hy)
    (by simp [fill]) (by simp [fill]) (by simp only [Multiset.sum_cons,Prod.fst_add,eq])
  apply Prod.ext eq
  exact add_right_cancel (by simpa only [Multiset.sum_cons,Prod.snd_add] using agree :
    x.2+fill.sum.2=y.2+fill.sum.2)

/-- A genuine vector-valued Freiman map on the *whole* selected
projection realizes every original retained band vertex. -/
theorem separated_original_band_freiman {n : ℕ} (C S : Finset (G × V)) (sub : S ⊆ C)
    (l : V →+ K) (b : K) (Q : Finset K) (band : ∀ x ∈ S, l x.2-b ∈ Q)
    (sep : ∀ v ∈ horizontalFiber ((n+1) • C-(n+1) • C) 0,
      l v ∈ (n+1) • Q-(n+1) • Q → v=0) :
    ∃ f : G → V, IsAddFreimanHom (n+1) (S.image Prod.fst : Set G) Set.univ f ∧
      ∀ x ∈ S, f x.1=x.2 := by
  classical
  let A := S.image Prod.fst
  let pick (x : A) : G × V := Classical.choose (mem_image.mp x.property)
  have actual (x : A) : pick x ∈ S ∧ (pick x).1=x.val := Classical.choose_spec (mem_image.mp x.property)
  let f (x : G) := if h : x ∈ A then (pick ⟨x,h⟩).2 else 0
  have entry (x : G) (hx : x ∈ A) : (x,f x) ∈ S := by
    have p := actual ⟨x,hx⟩
    have eq : pick ⟨x,hx⟩=(x,f x) := Prod.ext p.2 (by simp [f,hx])
    exact eq ▸ p.1
  have inj := separated_actual_band_projection C S sub l b Q band sep
  refine ⟨f,⟨fun _ _ => Set.mem_univ _,?_⟩,?_⟩
  · intro s t hs ht sc tc eq
    let g (x : G) := (x,f x)
    have expand (u : Multiset G) : (u.map g).sum=(u.sum,(u.map f).sum) := multiset_paired_sum u f
    have inside (u : Multiset G) (hu : ∀ x ∈ u, x ∈ A) (y : G × V) (hy : y ∈ u.map g) : y ∈ S := by
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
      exact entry x (hu x hx)
    have out := separated_actual_band_sums C S sub l b Q band sep (s.map g) (t.map g)
      (inside s (fun x hx => hs hx)) (inside t (fun x hx => ht hx))
      (by simpa only [Multiset.card_map] using sc) (by simpa only [Multiset.card_map] using tc)
      (by simpa only [expand] using eq)
    simpa only [expand] using out
  · intro x hx
    have ha : x.1 ∈ A := mem_image_of_mem Prod.fst hx
    exact congrArg Prod.snd (inj (entry _ ha) hx rfl)

end E138Regularity.PhysicalProbeSampling
