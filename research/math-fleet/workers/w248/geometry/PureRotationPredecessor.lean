import CentralSign

open scoped MatrixGroups
open OMA.S_mo_515077

namespace CayleyGrowth.PureRotationPredecessor

private abbrev rot := CentralSign.rotation
private abbrev trn := CentralSign.translation

private theorem first_outside {G : Type*} [Group G] (H : Subgroup G) (w : List G)
    (outside : w.prod ∉ H) :
    ∃ p a q, w = p ++ a :: q ∧ p.prod ∈ H ∧ a ∉ H := by
  classical
  induction w with
  | nil => exact (outside (by simp)).elim
  | cons x w ih =>
    by_cases hx : x ∈ H
    · have hw : w.prod ∉ H := fun h => outside (by simpa using H.mul_mem hx h)
      obtain ⟨p,a,q,eq,hp,ha⟩ := ih hw
      exact ⟨x::p,a,q,by simp [eq],by simpa using H.mul_mem hx hp,ha⟩
    · exact ⟨[],x,w,rfl,by simp,hx⟩

private theorem delete_first_rotation {n d : ℕ} {g : SL(2,ZMod n)}
    (outside : g ∉ Subgroup.zpowers (trn n))
    (comm : ∀ u ∈ Subgroup.zpowers (trn n), u * g = g * u)
    (hw : HasWordOfLength n g (d+1)) :
    HasWordOfLength n ((rot n)⁻¹*g) d ∨ HasWordOfLength n (rot n*g) d := by
  obtain ⟨w,len,letters,prod⟩ := hw
  obtain ⟨p,a,q,he,hp,ha⟩ := first_outside (Subgroup.zpowers (trn n)) w (by simpa only [prod] using outside)
  subst w
  have haG := letters a (List.mem_append_right _ (List.mem_cons_self ..))
  change a ∈ ({rot n,(rot n)⁻¹,trn n,(trn n)⁻¹} : Set (SL(2,ZMod n))) at haG
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at haG
  have ar : a = rot n ∨ a = (rot n)⁻¹ := by
    rcases haG with h|h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (ha (by rw [h]; exact Subgroup.mem_zpowers _)).elim
    · exact (ha (by rw [h]; exact (Subgroup.zpowers (trn n)).inv_mem (Subgroup.mem_zpowers _))).elim
  have pg : p.prod * (a*q.prod) = g := by simpa only [List.prod_append,List.prod_cons] using prod
  have cy : a * (q.prod*p.prod) = g := by
    apply mul_left_cancel (a := p.prod)
    calc
      _ = (p.prod*(a*q.prod))*p.prod := by simp only [mul_assoc]
      _ = g*p.prod := by rw [pg]
      _ = p.prod*g := (comm _ hp).symm
  have rest : HasWordOfLength n (a⁻¹*g) d := by
    refine ⟨q++p,?_,?_,?_⟩
    · simp only [List.length_append,List.length_cons] at len ⊢
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact letters _ (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      · exact letters _ (List.mem_append_left _ hx)
    · rw [List.prod_append,←cy]
      simp
  rcases ar with rfl|rfl
  · exact Or.inl rest
  · exact Or.inr (by simpa only [inv_inv] using rest)

private theorem pow_coordinates (n : ℕ) (k : ℤ) :
    (((trn n)^k : SL(2,ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0 = 1 ∧
    (((trn n)^k : SL(2,ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0 = 0 := by
  rw [show (trn n)^k = Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) (ModularGroup.T^k)
       from (map_zpow _ _ _).symm]
  change (Int.castRingHom (ZMod n)) (((ModularGroup.T^k : SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) = 1 ∧
    (Int.castRingHom (ZMod n)) (((ModularGroup.T^k : SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = 0
  rw [ModularGroup.coe_T_zpow]
  simp

private theorem rotation_outside {n : ℕ} (hn : 2 < n) :
    rot n ∉ Subgroup.zpowers (trn n) := by
  let : Fact (1 < n) := ⟨by omega⟩
  rintro ⟨k,hk⟩
  have eh := congrArg (fun g : SL(2,ZMod n) => (g : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0) hk
  have hs : ((rot n : SL(2,ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0 = 1 := by
    change (Int.castRingHom (ZMod n))
      ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = 1
    norm_num [ModularGroup.S]
  exact zero_ne_one ((pow_coordinates n k).2.symm.trans (eh.trans hs))

private theorem neg_one_outside {n : ℕ} (hn : 2 < n) :
    -(1 : SL(2,ZMod n)) ∉ Subgroup.zpowers (trn n) := by
  let : Fact (2 < n) := ⟨hn⟩
  rintro ⟨k,hk⟩
  have eh := congrArg (fun g : SL(2,ZMod n) => (g : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0) hk
  have e1 : (((trn n)^k : SL(2,ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0 = -1 := by simpa using eh
  exact ZMod.neg_one_ne_one (e1.symm.trans (pow_coordinates n k).1)

private theorem prepend {n d : ℕ} {g a : SL(2,ZMod n)} (ha : a ∈ generators n)
    (hw : HasWordOfLength n g d) : HasWordOfLength n (a*g) (d+1) := by
  obtain ⟨w,len,letters,prod⟩ := hw
  exact ⟨a::w,by simp [len],fun x hx => by rcases List.mem_cons.mp hx with rfl|hx; exact ha; exact letters _ hx,
     by simp [prod]⟩

/-- The registered exact word lengths in a negative pure translation coset are
the registered lengths of its adjacent rotation-translation coset, shifted by one. -/
theorem negative_translation_iff {n d : ℕ} (hn : 2 < n) (k : ℤ) :
    HasWordOfLength n (-((CentralSign.translation n)^k)) (d+1) ↔
    HasWordOfLength n (CentralSign.rotation n * (CentralSign.translation n)^k) d := by
  let H := Subgroup.zpowers (trn n)
  let t := (trn n)^k
  have ht : t ∈ H := ⟨k,rfl⟩
  have hi := H.inv_mem ht
  have negT : -t ∉ H := by
    intro h
    apply neg_one_outside hn
    simpa [neg_mul] using H.mul_mem h hi
  have negRot : -(rot n) ∉ H := by
    rw [← CentralSign.rotation_inv]
    exact fun h => rotation_outside hn (by simpa using H.inv_mem h)
  have negMix : -(rot n*t) ∉ H := by
    intro h
    apply negRot
    simpa [mul_assoc,neg_mul] using H.mul_mem h hi
  constructor
  · intro hw
    obtain w|w := delete_first_rotation negT (g := -t) (fun u hu => by
      rcases hu with ⟨j,rfl⟩
      change (trn n)^j * -((trn n)^k) = -((trn n)^k) * (trn n)^j
      rw [mul_neg,neg_mul,←zpow_add,←zpow_add,add_comm j k]) hw
    · simpa only [CentralSign.rotation_inv, neg_mul, mul_neg, neg_neg] using w
    · have hnw : HasWordOfLength n (-(rot n*t)) d := by simpa only [mul_neg] using w
      simpa only [neg_neg] using CentralSign.neg_word_of_not_translation negMix hnw
  · intro hw
    have hr : rot n ∈ generators n := by simp [rot,CentralSign.rotation,generators]
    have h := prepend hr hw
    have hi2 : rot n * -(rot n) = 1 := by rw [←CentralSign.rotation_inv]; simp
    have sq : rot n * rot n = -(1 : SL(2,ZMod n)) := by
      simpa only [mul_neg,neg_neg] using congrArg (fun y : SL(2,ZMod n) => -y) hi2
    simpa only [←mul_assoc,sq,neg_mul,one_mul] using h

end CayleyGrowth.PureRotationPredecessor

#print axioms CayleyGrowth.PureRotationPredecessor.negative_translation_iff
