prelude
import RamseyUniversalityGrowing
import Init.Data.List.Nat.Pairwise

namespace Erdos77Universality

def leftHalf {t : Nat} (i : Fin t) : Fin (2*t) := ⟨i.val,by have := i.isLt; omega⟩
def rightHalf {t : Nat} (i : Fin t) : Fin (2*t) := ⟨t+i.val,by have := i.isLt; omega⟩

/-- No square submatrix of the specified two-valued matrix is a larger
identity matrix. Ordinary linear rank over any field implies this condition. -/
def IdentityCap {V A : Type} (M : V → V → A) (zero one : A) (r : Nat) : Prop :=
  ∀ n (u w : Fin n → V), (∀ i j, M (u i) (w j) = if i=j then one else zero) → n≤r

private theorem split_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases e : p a <;> simp [List.filter,e] <;> omega

/-- To approximate a t-by-t identity block by a matrix with identity minors
of order at most r, one must edit entries in at least t-r different rows. -/
theorem identity_edited_rows {V A : Type} (M : V → V → A) (zero one : A) (r t : Nat)
    (bounded : IdentityCap M zero one r) (u w : Fin t → V) :
    ∃ bad : List (Fin t), bad.Nodup ∧ t-r≤bad.length ∧
      ∀ i ∈ bad, ∃ j, M (u i) (w j) ≠ if i=j then one else zero := by
  classical
  let test := fun i : Fin t => decide (∀ j : Fin t, M (u i) (w j) = if i=j then one else zero)
  let I := (List.finRange t).filter test
  let D := (List.finRange t).filter fun i => !(test i)
  have Inodup : I.Nodup := List.filter_sublist.nodup (List.nodup_finRange t)
  have Dnodup : D.Nodup := List.filter_sublist.nodup (List.nodup_finRange t)
  let f := fun i : Fin I.length => I[i.val]
  have fi (i j : Fin I.length) : f i = f j ↔ i=j := by
    constructor
    · intro e
      exact Fin.ext ((List.getElem_inj Inodup).mp e)
    · exact congrArg f
  have small := bounded I.length (fun i => u (f i)) (fun j => w (f j)) (by
    intro i j
    have mem : f i ∈ I := List.getElem_mem i.isLt
    have intact : ∀ h : Fin t, M (u (f i)) (w h) = if f i=h then one else zero :=
      of_decide_eq_true (List.mem_filter.mp mem).2
    simpa only [fi] using intact (f j))
  have counts : I.length + D.length = t := by
    simpa only [I,D,List.length_finRange] using split_length (List.finRange t) test
  refine ⟨D,Dnodup,by omega,?_⟩
  intro i hi
  apply Classical.byContradiction
  intro no
  have intact (j : Fin t) : M (u i) (w j) = if i=j then one else zero :=
    Classical.byContradiction (fun ne => no ⟨j,ne⟩)
  have hbad := (List.mem_filter.mp hi).2
  simp [test,intact] at hbad

/-- A Ramsey host above the explicit finite scale has q disjoint identity
blocks. For every proposed low-identity-rank matrix, each block requires
edits in at least t-r distinct rows. All blocks and their support are fixed
before the approximating matrix is chosen. -/
theorem robust_identity_blocks {V : Type} (R : V → V → Bool) (k t q : Nat)
    (kp : 0<k) (tp : 0<t) (width : 2*t≤k+1) (S : List V) (uniq : S.Nodup)
    (cap : ∀ c L, Mono R c S L → L.length≤k)
    (scale : ((k.log2+1)+(k.log2+1)*(2*t))*((k.log2+1)*2)<(k-2)/2)
    (order : 2^((k-2)/2)≤S.length) (space : 2*((2*t)*(q-1))≤S.length) :
    ∃ e : Fin q → Fin (2*t) → V, (∀ j i, e j i∈S) ∧
      (∀ j i l, i≠l → e j i≠e j l) ∧ (∀ j l, j≠l → ∀ u v, e j u≠e l v) ∧
      (∀ j (a b : Fin t), R (e j (leftHalf a)) (e j (rightHalf b)) = decide (a=b)) ∧
      ∀ (A : Type) (M : V → V → A) (zero one : A) (r : Nat),
        IdentityCap M zero one r → ∀ j, ∃ bad : List (Fin t), bad.Nodup ∧
          t-r≤bad.length ∧ ∀ a ∈ bad, ∃ b : Fin t,
            M (e j (leftHalf a)) (e j (rightHalf b)) ≠
              if R (e j (leftHalf a)) (e j (rightHalf b)) then one else zero := by
  let template := fun (_ : Fin q) (i j : Fin (2*t)) => decide (j.val=t+i.val)
  obtain ⟨e,into,inj,disjoint,reads⟩ := pack_growing R k (2*t) q kp (by omega) width
    template S uniq cap scale order space
  have cross (j : Fin q) (a b : Fin t) :
      R (e j (leftHalf a)) (e j (rightHalf b)) = decide (a=b) := by
    have h : (leftHalf a).val < (rightHalf b).val := by
      have := a.isLt
      change a.val < t+b.val
      omega
    rw [reads j _ _ h]
    change decide (t+b.val = t+a.val) = decide (a=b)
    by_cases h : a=b
    · simp [h]
    · have ne : t+b.val ≠ t+a.val := fun eq => h (Fin.ext (by omega))
      simp only [ne,h,decide_false]
  refine ⟨e,into,inj,disjoint,cross,?_⟩
  intro A M zero one r bounded j
  obtain ⟨bad,unq,many,edits⟩ := identity_edited_rows M zero one r t bounded
    (fun a => e j (leftHalf a)) (fun b => e j (rightHalf b))
  refine ⟨bad,unq,many,?_⟩
  intro a ha
  obtain ⟨b,ne⟩ := edits a ha
  exact ⟨b,by simpa only [cross,decide_eq_true_eq] using ne⟩


/-- A hereditary test of the off-diagonal entries cannot pass on an entire
large subset if the test forbids the t-by-t identity pattern. -/
theorem forbidden_test_set_small {V A : Type} (R : V → V → Bool) (M : V → V → A)
    (passes : A → Bool → Prop) (k C d t : Nat) (tp : 0<t) (cp : 0<C)
    (slack : k+1≤C) (width : 2*t≤C) (gap : k*k<2^d)
    (forbidden : ¬∃ u w : Fin t → V, ∀ i j, passes (M (u i) (w j)) (decide (i=j)))
    (S : List V) (uniq : S.Nodup) (cap : ∀ c L, Mono R c S L → L.length≤k)
    (agree : ∀ x ∈ S, ∀ y ∈ S, x≠y → passes (M x y) (R x y)) :
    S.length < ((2*t)*C^(2*t))^d := by
  by_cases large : ((2*t)*C^(2*t))^d ≤ S.length
  · let H := fun (i j : Fin (2*t)) => decide (j.val=t+i.val)
    obtain ⟨e,inj,inside,edges⟩ := induced R H k C d (by omega) cp slack width S uniq cap large gap
    apply False.elim
    apply forbidden
    refine ⟨fun i => e (leftHalf i),fun j => e (rightHalf j),?_⟩
    intro a b
    have lt : (leftHalf a).val < (rightHalf b).val := by
      have := a.isLt
      change a.val < t+b.val
      omega
    have ne : e (leftHalf a) ≠ e (rightHalf b) := inj _ _ (fun h => (Nat.ne_of_lt lt) (congrArg Fin.val h))
    have q := agree _ (inside _) _ (inside _) ne
    rw [edges _ _ lt] at q
    change passes _ (decide (t+b.val=t+a.val)) at q
    by_cases eq : a=b
    · simpa [eq] using q
    · have no : t+b.val ≠ t+a.val := fun h => eq (Fin.ext (by omega))
      simpa only [no,eq,decide_false] using q
  · omega

/-- Exact agreement with a low-rank matrix is an instance of the universal
entry test. -/
theorem agreement_set_small {V A : Type} (R : V → V → Bool) (M : V → V → A)
    (zero one : A) (k C d t r : Nat) (tp : 0<t) (cp : 0<C) (slack : k+1≤C)
    (width : 2*t≤C) (gap : k*k<2^d) (low : r<t) (bounded : IdentityCap M zero one r)
    (S : List V) (uniq : S.Nodup) (cap : ∀ c L, Mono R c S L → L.length≤k)
    (agree : ∀ x ∈ S, ∀ y ∈ S, x≠y → M x y = if R x y then one else zero) :
    S.length < ((2*t)*C^(2*t))^d := by
  apply forbidden_test_set_small R M (fun z b => z=if b then one else zero)
    k C d t tp cp slack width gap _ S uniq cap agree
  intro existsTest
  obtain ⟨u,w,test⟩ := existsTest
  have bound := bounded t u w (by
    intro i j
    simpa only [decide_eq_true_eq] using test i j)
  omega

end Erdos77Universality

#print axioms Erdos77Universality.identity_edited_rows
#print axioms Erdos77Universality.robust_identity_blocks
#print axioms Erdos77Universality.agreement_set_small
#print axioms Erdos77Universality.forbidden_test_set_small
