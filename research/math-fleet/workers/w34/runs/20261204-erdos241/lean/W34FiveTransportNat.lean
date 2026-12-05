import W34FiveTransport
import W34SignedSupport

/-!
# Five-label transport for the original integer interval model
-/

open scoped BigOperators

namespace W34FiveTransportNat

open W34SignedSupport

theorem restore_cast (A : Finset ℕ) (M : Multiset ℤ)
    (hs : ∀ x ∈ M, x ∈ castSet A) :
    (M.map Int.toNat).map (fun n : ℕ => (n : ℤ)) = M := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons x T ih =>
    obtain ⟨n,_,hn⟩ := Finset.mem_image.mp (hs x (Multiset.mem_cons.mpr (Or.inl rfl)))
    have hx : ((Int.toNat x : ℕ) : ℤ) = x := by rw [← hn]; simp
    have ht : ∀ y ∈ T, y ∈ castSet A := fun y hy => hs y (Multiset.mem_cons.mpr (Or.inr hy))
    simp only [Multiset.map_cons,hx,ih ht]

theorem sum_cast (M : Multiset ℕ) :
    (M.sum : ℤ) = (M.map (fun n : ℕ => (n : ℤ))).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x T ih => simp only [Multiset.sum_cons,Multiset.map_cons,Nat.cast_add,ih]

theorem cast_isB3 {A : Finset ℕ} (hB3 : W34Signed.IsB3 A) :
    W34GroupSigned.IsB3 (castSet A) := by
  intro M T hM hT hsM hsT heq
  have hsup (U : Multiset ℤ) (hs : ∀ x ∈ U, x ∈ castSet A) :
      ∀ n ∈ U.map Int.toNat, n ∈ A := by
    intro n hn
    obtain ⟨y,hy,hyn⟩ := Multiset.mem_map.mp hn
    obtain ⟨a,ha,hay⟩ := Finset.mem_image.mp (hs y hy)
    rw [← hyn,← hay]
    simpa using ha
  have hsum : (M.map Int.toNat).sum = (T.map Int.toNat).sum := by
    have h : (((M.map Int.toNat).sum : ℕ) : ℤ) = (((T.map Int.toNat).sum : ℕ) : ℤ) := by
      rw [sum_cast,sum_cast,restore_cast A M hsM,restore_cast A T hsT]
      exact heq
    exact_mod_cast h
  have ht := hB3 (M.map Int.toNat) (T.map Int.toNat)
    (by simpa only [Multiset.card_map] using hM)
    (by simpa only [Multiset.card_map] using hT)
    (hsup M hsM) (hsup T hsT) hsum
  calc
    M = (M.map Int.toNat).map (fun n : ℕ => (n : ℤ)) := (restore_cast A M hsM).symm
    _ = (T.map Int.toNat).map (fun n : ℕ => (n : ℤ)) :=
      congrArg (Multiset.map (fun n : ℕ => (n : ℤ))) ht
    _ = T := restore_cast A T hsT

theorem cast_signedSupport (A : Finset ℕ) :
    W34GroupSigned.signedSupport (castSet A) = fullSignedImage A := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨⟨a,b⟩,c⟩,hp,he⟩ := Finset.mem_image.mp hx
    obtain ⟨hab,hc⟩ := Finset.mem_product.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image.mpr ⟨((i,j),k),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hk⟩,he⟩
  · intro hx
    obtain ⟨⟨⟨a,b⟩,c⟩,hp,he⟩ := Finset.mem_image.mp hx
    obtain ⟨hab,hc⟩ := Finset.mem_product.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    have hcast (n : ℕ) (hn : n ∈ A) : (n : ℤ) ∈ castSet A :=
      Finset.mem_image.mpr ⟨n,hn,rfl⟩
    exact Finset.mem_image.mpr ⟨(((a:ℤ),(b:ℤ)),(c:ℤ)),Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hcast a ha,hcast b hb⟩,hcast c hc⟩,he⟩

theorem signed_support_transport {A : Finset ℕ} (hB3 : W34Signed.IsB3 A) (x : ℤ) :
    |(∑ a ∈ A, ∑ b ∈ A, W34GroupSigned.indicator (fullSignedImage A) (x+(a:ℤ)-b)) -
      (∑ a ∈ A, ∑ b ∈ A, W34GroupSigned.indicator (fullSignedImage A) ((a:ℤ)+b-x))| ≤
      3*(A.card : ℤ) := by
  have h := W34FiveTransport.signed_support_transport (cast_isB3 hB3) x
  have hsum (f : ℤ → ℤ) : (∑ z ∈ castSet A, f z) = ∑ n ∈ A, f (n:ℤ) := by
    apply Finset.sum_image
    intro a _ b _ he
    change (a:ℤ) = (b:ℤ) at he
    exact_mod_cast he
  simpa only [cast_signedSupport,card_castSet,hsum] using h

end W34FiveTransportNat
