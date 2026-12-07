import Mathlib

namespace FleetHelpers.PairAugmentation

variable {V : Type*} [DecidableEq V]

def faces (F : Finset (Finset V)) (q : Finset V) : Prop :=
  ∀ t ∈ q.powersetCard 3, t ∈ F

def tetraFree (F : Finset (Finset V)) : Prop := ∀ q, q.card = 4 → ¬faces F q

def packet (a b : V) (s : Finset V) : Finset (Finset V) := s.image (fun x => {a,b,x})

theorem packet_has_marks {a b : V} {s : Finset V} {t : Finset V} (h : t ∈ packet a b s) :
    a ∈ t ∧ b ∈ t := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
  simp

private theorem input_mem {a b x : V} {s : Finset V} (xa : x ≠ a) (xb : x ≠ b)
    (h : {a,b,x} ∈ packet a b s) : x ∈ s := by
  obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp h
  have hx : x ∈ ({a,b,y} : Finset V) := by rw [eq]; simp
  have hxy : x = y := by simpa [xa,xb] using hx
  exact hxy ▸ hy

theorem packet_card (a b : V) (s : Finset V) (ha : a ∉ s) (hb : b ∉ s) :
    (packet a b s).card = s.card := by
  apply Finset.card_image_of_injOn
  intro x hx y _ eq
  have same : ({a,b,x} : Finset V) = {a,b,y} := eq
  have h : x ∈ ({a,b,y} : Finset V) := by rw [←same]; simp
  have xa : x ≠ a := fun e => ha (e ▸ hx)
  have xb : x ≠ b := fun e => hb (e ▸ hx)
  simpa [xa,xb] using h

theorem augmentation_card {a b : V} {F : Finset (Finset V)} {s : Finset V}
    (uncovered : ∀ t ∈ F, ¬(a ∈ t ∧ b ∈ t)) (ha : a ∉ s) (hb : b ∉ s) :
    (F ∪ packet a b s).card = F.card + s.card := by
  have h : Disjoint F (packet a b s) := by
    apply Finset.disjoint_left.mpr
    intro t ht hn
    exact uncovered t ht (packet_has_marks hn)
  rw [Finset.card_union_of_disjoint h, packet_card a b s ha hb]

theorem augmentation_free {a b : V} {F : Finset (Finset V)} {s : Finset V}
    (ab : a ≠ b) (old : tetraFree F) (uncovered : ∀ t ∈ F, ¬(a ∈ t ∧ b ∈ t))
    (independent : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      {a,x,y} ∉ F ∨ {b,x,y} ∉ F) : tetraFree (F ∪ packet a b s) := by
  intro q hq full
  by_cases both : a ∈ q ∧ b ∈ q
  · obtain ⟨ha,hb⟩ := both
    let rest := (q.erase a).erase b
    have hb' : b ∈ q.erase a := Finset.mem_erase.mpr ⟨ab.symm,hb⟩
    have hr : rest.card = 2 := by
      rw [show rest = (q.erase a).erase b from rfl, Finset.card_erase_of_mem hb',
        Finset.card_erase_of_mem ha, hq]
    obtain ⟨x,y,xy,he⟩ := Finset.card_eq_two.mp hr
    have locate (z : V) (hz : z ∈ ({x,y} : Finset V)) : z ≠ b ∧ z ≠ a ∧ z ∈ q := by
      have hz' : z ∈ rest := by rw [he]; exact hz
      exact ⟨(Finset.mem_erase.mp hz').1,Finset.mem_erase.mp (Finset.mem_erase.mp hz').2⟩
    obtain ⟨xb,xa,xq⟩ := locate x (by simp)
    obtain ⟨yb,ya,yq⟩ := locate y (by simp)
    have face (i j k : V) (hi : i ∈ q) (hj : j ∈ q) (hk : k ∈ q)
        (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : {i,j,k} ∈ F ∪ packet a b s := by
      apply full
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_,by simp [ij,ik,jk]⟩
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hi
      · exact hj
      · exact hk
    have incoming (z : V) (za : z ≠ a) (zb : z ≠ b) (zq : z ∈ q) : z ∈ s := by
      rcases Finset.mem_union.mp (face a b z ha hb zq ab za.symm zb.symm) with f | g
      · exact False.elim (uncovered _ f (by simp))
      · exact input_mem za zb g
    have l := face a x y ha xq yq xa.symm ya.symm xy
    have r := face b x y hb xq yq xb.symm yb.symm xy
    have lf : ({a,x,y} : Finset V) ∈ F := by
      rcases Finset.mem_union.mp l with f | g
      · exact f
      · have bad := (packet_has_marks g).2
        simp [ab.symm,xb.symm,yb.symm] at bad
    have rf : ({b,x,y} : Finset V) ∈ F := by
      rcases Finset.mem_union.mp r with f | g
      · exact f
      · have bad := (packet_has_marks g).1
        simp [ab,xa.symm,ya.symm] at bad
    exact (independent x (incoming x xa xb xq) y (incoming y ya yb yq) xy).elim (· lf) (· rf)
  · apply old q hq
    intro t ht
    rcases Finset.mem_union.mp (full t ht) with f | g
    · exact f
    · have sub := (Finset.mem_powersetCard.mp ht).1
      have h := packet_has_marks g
      exact False.elim (both ⟨sub h.1,sub h.2⟩)

end FleetHelpers.PairAugmentation
