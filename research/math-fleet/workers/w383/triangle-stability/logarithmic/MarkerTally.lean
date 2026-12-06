import BandCounting
import ThreeWhite
import JumpCounts

namespace Rule30TriangleLog
open Rule30TriangleBand Rule30TriangleSum Rule30LeftClocks

theorem win_as_sum (f : Nat → Nat) (R H : Nat) :
    win f R H=∑j ∈ Finset.range H, f (R+j) := by
  induction H with
  | zero => simp [win]
  | succ H ih => simp only [win,Finset.sum_range_succ,ih]

theorem count_anchors (f : Nat → Nat) (H : Nat) (S : Finset Nat)
    (inside : ∀j ∈ S,j<H) (hit : ∀j ∈ S,1≤f j) :
    S.card≤win f 0 H := by
  classical
  rw [win_as_sum]
  simp only [Nat.zero_add]
  calc
    S.card = ∑_j ∈ S,(1:Nat) := by simp
    _ ≤ ∑j ∈ S,f j := Finset.sum_le_sum hit
    _ ≤ ∑j ∈ Finset.range H,f j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj=>Finset.mem_range.mpr (inside j hj)) (fun _ _ _=>Nat.zero_le _)

theorem three_per_marker (f : Nat → Nat) (H : Nat) (S : Finset Nat)
    (spacing : ∀i ∈ S,∀j ∈ S,i<j → i+3≤j)
    (room : ∀j ∈ S,j+2<H) (hit : ∀j ∈ S,∀k,k<3 → 1≤f (j+k)) :
    3*S.card≤win f 0 H := by
  classical
  let pairs:=S.product (Finset.range 3)
  let key:=fun w : Nat×Nat=>w.1+w.2
  have inj : Set.InjOn key (pairs : Set (Nat×Nat)) := by
    rintro ⟨i,k⟩ a ⟨j,l⟩ b eq
    change (i,k)∈S.product (Finset.range 3) at a
    change (j,l)∈S.product (Finset.range 3) at b
    obtain ⟨ai,ak⟩:=Finset.mem_product.mp a
    obtain ⟨bj,bl⟩:=Finset.mem_product.mp b
    have hk:=Finset.mem_range.mp ak
    have hl:=Finset.mem_range.mp bl
    change i+k=j+l at eq
    have ij : i=j := by
      apply Classical.byContradiction
      intro ne
      rcases Nat.lt_or_gt_of_ne ne with l|g
      · have z:=spacing i ai j bj l; omega
      · have z:=spacing j bj i ai g; omega
    apply Prod.ext <;> simp only <;> omega
  have count:=(Finset.card_image_iff.mpr inj)
  change (pairs.image key).card=pairs.card at count
  have bound:=count_anchors f H (pairs.image key) (by
    intro n hn
    obtain ⟨⟨j,k⟩,mem,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hj,hk⟩:=Finset.mem_product.mp mem
    have h:=room j hj
    have b:=Finset.mem_range.mp hk
    change j+k<H
    omega) (by
    intro n hn
    obtain ⟨⟨j,k⟩,mem,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hj,hk⟩:=Finset.mem_product.mp mem
    exact hit j hj k (Finset.mem_range.mp hk))
  rw [count] at bound
  simpa [pairs,Nat.mul_comm] using bound

theorem time_pairs (f : Nat → Nat) (m A p N : Nat)
    (hit : ∀t,A≤t → m≤f t+f (t+p)) :
    m*(N-(A+p))≤2*totalN f N := by
  have aux (n : Nat) : m*n≤win f A n+win f (A+p) n := by
    induction n with
    | zero => simp [win]
    | succ n ih =>
      have e:=hit (A+n) (by omega)
      rw [show A+n+p=A+p+n by omega] at e
      simp only [win,Nat.mul_succ]
      omega
  by_cases old : A+p≤N
  · let n:=N-(A+p)
    have h1:=win_subset f A n N (by dsimp [n]; omega)
    have h2:=win_subset f (A+p) n N (by dsimp [n]; omega)
    have e:=aux n
    have eq (k : Nat) : win f 0 k=totalN f k := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [win,totalN,Nat.zero_add,ih]
    rw [eq] at h1 h2
    change m*n≤2*totalN f N
    omega
  · rw [show N-(A+p)=0 by omega]
    simp

end Rule30TriangleLog
#print axioms Rule30TriangleLog.three_per_marker
#print axioms Rule30TriangleLog.time_pairs
