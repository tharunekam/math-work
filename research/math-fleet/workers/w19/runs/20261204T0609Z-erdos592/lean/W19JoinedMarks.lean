import W19NestFirstMarks
import Mathlib.Order.Fin.Basic

/-!
Glue two increasing enumerations of marks at a common endpoint. Neither
component loses its boundary mark and the physical seam is counted once.
-/

namespace W19JoinedMarks

open W19GapTree W19NestFirstGeometry

variable {k l m n : ℕ}

private def J (e : Fin (k+1) ↪o Fin (m+1)) (f : Fin (l+1) ↪o Fin (n+1)) :
    Fin (k+l+1) → Fin (m+n+1) :=
  Fin.addCases (m:=k) (n:=l+1) (fun a : Fin k => leftLeaf n (e a.castSucc)) (fun b => rightLeaf m (f b))

private theorem Jright (e : Fin (k+1) ↪o Fin (m+1)) (f : Fin (l+1) ↪o Fin (n+1))
    (i : Fin (l+1)) : J e f (rightLeaf k i) = rightLeaf m (f i) := by
  change J e f (i.natAdd k) = _
  simp only [J, Fin.addCases_right]

private theorem Jleft (e : Fin (k+1) ↪o Fin (m+1)) (f : Fin (l+1) ↪o Fin (n+1))
    (he : e (Fin.last k)=Fin.last m) (hf : f 0=0) (i : Fin (k+1)) :
    J e f (leftLeaf l i) = leftLeaf n (e i) := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · rw [seam k l,Jright,hf,he,seam]
  · change J e f (a.castAdd (l+1)) = _
    simp only [J,Fin.addCases_left]

def joined (e : Fin (k+1) ↪o Fin (m+1)) (f : Fin (l+1) ↪o Fin (n+1))
    (he : e (Fin.last k)=Fin.last m) (hf : f 0=0) : Fin (k+l+1) ↪o Fin (m+n+1) :=
  OrderEmbedding.ofStrictMono (J e f) (by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · change J e f (leftLeaf l a.castSucc) < J e f (leftLeaf l a.succ)
      rw [Jleft e f he hf,Jleft e f he hf]
      exact (leftLeaf n).strictMono (e.strictMono Fin.castSucc_lt_succ)
    · change J e f (rightLeaf k b.castSucc) < J e f (rightLeaf k b.succ)
      rw [Jright,Jright]
      exact (rightLeaf m).strictMono (f.strictMono Fin.castSucc_lt_succ))

variable (e : Fin (k+1) ↪o Fin (m+1)) (f : Fin (l+1) ↪o Fin (n+1))
  (he : e (Fin.last k)=Fin.last m) (hf : f 0=0)

theorem joined_left (i : Fin (k+1)) :
    joined e f he hf (leftLeaf l i) = leftLeaf n (e i) := Jleft e f he hf i

theorem joined_right (i : Fin (l+1)) :
    joined e f he hf (rightLeaf k i) = rightLeaf m (f i) := Jright e f i

theorem joined_range (j : Fin (m+n+1)) :
    (∃ i, joined e f he hf i=j) ↔
      (∃ a, leftLeaf n (e a)=j) ∨ (∃ b, rightLeaf m (f b)=j) := by
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.addCases (m:=k) (n:=l+1) (fun a => ?_) (fun b => ?_) i
    · exact Or.inl ⟨a.castSucc,(joined_left e f he hf a.castSucc).symm⟩
    · exact Or.inr ⟨b,(joined_right e f he hf b).symm⟩
  · rintro (⟨a,rfl⟩|⟨b,rfl⟩)
    · exact ⟨leftLeaf l a,joined_left e f he hf a⟩
    · exact ⟨rightLeaf k b,joined_right e f he hf b⟩

theorem range_left (j : Fin (m+1)) :
    (∃ i, joined e f he hf i=leftLeaf n j) ↔ ∃ a, e a=j := by
  rw [joined_range]
  constructor
  · rintro (⟨a,ha⟩|⟨b,hb⟩)
    · exact ⟨a,(leftLeaf n).injective ha⟩
    · have h := congrArg Fin.val hb
      simp only [rightLeaf_val,leftLeaf_val] at h
      have hj := j.isLt
      exact ⟨Fin.last k,he.trans (Fin.ext (by change m=j.val; omega))⟩
  · rintro ⟨a,rfl⟩
    exact Or.inl ⟨a,rfl⟩

theorem range_right (j : Fin (n+1)) :
    (∃ i, joined e f he hf i=rightLeaf m j) ↔ ∃ b, f b=j := by
  rw [joined_range]
  constructor
  · rintro (⟨a,ha⟩|⟨b,hb⟩)
    · have h := congrArg Fin.val ha
      simp only [rightLeaf_val,leftLeaf_val] at h
      have h' := (e a).isLt
      exact ⟨0,hf.trans (Fin.ext (by change 0=j.val; omega))⟩
    · exact ⟨b,(rightLeaf m).injective hb⟩
  · rintro ⟨b,rfl⟩
    exact Or.inr ⟨b,rfl⟩

theorem adjacent (g : Fin m → ℕ) (h : Fin n → ℕ) (x : Fin k → ℕ) (y : Fin l → ℕ)
    (hx : ∀ a, intervalMax g (e a.castSucc) (e a.succ) = x a)
    (hy : ∀ b, intervalMax h (f b.castSucc) (f b.succ) = y b) (i : Fin (k+l)) :
    intervalMax (joinGaps g h) (joined e f he hf i.castSucc)
      (joined e f he hf i.succ) = joinGaps x y i := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · change intervalMax _ (joined e f he hf (leftLeaf l a.castSucc))
      (joined e f he hf (leftLeaf l a.succ)) = _
    rw [joined_left,joined_left,intervalMax_left,hx]
    simp only [joinGaps,Fin.addCases_left]
  · change intervalMax _ (joined e f he hf (rightLeaf k b.castSucc))
      (joined e f he hf (rightLeaf k b.succ)) = _
    rw [joined_right,joined_right,intervalMax_right,hy]
    simp only [joinGaps,Fin.addCases_right]

end W19JoinedMarks
