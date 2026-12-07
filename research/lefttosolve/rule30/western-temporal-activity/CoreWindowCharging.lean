prelude
import Init.Omega

namespace Rule30WindowSum

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

private theorem add (a b : Nat → Nat) (n : Nat) :
    total (fun i=>a i+b i) n=total a n+total b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem zero (n : Nat) : total (fun _=>0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]

private theorem exchange (f : Nat → Nat → Nat) (n m : Nat) :
    total (fun i=>total (f i) m) n=total (fun j=>total (fun i=>f i j) n) m := by
  induction n with
  | zero => exact (zero m).symm
  | succ n ih => simp only [total,add,ih]

private theorem mono (f g : Nat → Nat) (n : Nat) (h : ∀ i, i<n → f i≤g i) :
    total f n≤total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi=>h i (by omega))) (h n (by omega))

private theorem single (k n : Nat) :
    total (fun i=>if i=k then 1 else 0) n=(if k<n then 1 else 0) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    split <;> split <;> split <;> omega

private theorem hit_bound (f : Nat → Nat) (P : Nat → Bool) (n m : Nat)
    (valid : ∀ i, i<n → P i=true → f i<m)
    (inj : ∀ i j, i<n → j<n → P i=true → P j=true → f i=f j → i=j) :
    total (fun i=>if P i then 1 else 0) n≤m := by
  classical
  let cell (i v : Nat) := if P i then (if v=f i then 1 else 0) else 0
  have row (i : Nat) (hi : i<n) : (if P i then 1 else 0)≤total (cell i) m := by
    cases h : P i with
    | false => simp [cell,h,zero]
    | true => simp [cell,h,single,valid i hi h]
  have col (v : Nat) : total (fun i=>cell i v) n≤1 := by
    by_cases h : ∃ i, i<n ∧ P i=true ∧ f i=v
    · obtain ⟨t,ht,pt,ft⟩:=h
      have bd (i : Nat) (hi : i<n) : cell i v≤(if i=t then 1 else 0) := by
        by_cases p : P i=true
        · by_cases q : v=f i
          · have e:=inj i t hi ht p pt (q.symm.trans ft.symm)
            simp [cell,q,e,pt]
          · simp [cell,p,q]
        · simp [cell,p]
      have b:=mono _ _ n bd
      simpa [single,ht] using b
    · have bd (i : Nat) (hi : i<n) : cell i v≤0 := by
        by_cases p : P i=true
        · have q : v≠f i := fun eq=>h ⟨i,hi,p,eq.symm⟩
          simp [cell,p,q]
        · simp [cell,p]
      have b:=mono _ _ n bd
      rw [zero] at b
      omega
  have left:=mono _ _ n row
  rw [exchange] at left
  have right:=mono _ (fun _=>1) m (fun j _=>col j)
  have ones (k : Nat) : total (fun _=>1) k=k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [total,ih]
  rw [ones] at right
  exact Nat.le_trans left right

/-- Marks are nonconsecutive. Each mark sees a selected event within 2d forward
positions, so one event can pay for at most d marks. -/
theorem separated_forward (P E : Nat → Bool) (n m d : Nat)
    (cover : ∀ t, t<n → P t=true → ∃ s, s<m ∧ E s=true ∧ t≤s ∧ s<t+2*d)
    (gap : ∀ t, t+1<n → P t=true → P (t+1)=false) :
    total (fun t=>if P t then 1 else 0) n≤d*total (fun s=>if E s then 1 else 0) m := by
  classical
  let f (t : Nat) := if h : t<n ∧ P t=true then (cover t h.1 h.2).choose else 0
  have spec (t : Nat) (ht : t<n) (pt : P t=true) :
      f t<m ∧ E (f t)=true ∧ t≤f t ∧ f t<t+2*d := by
    simpa [f,ht,pt] using (cover t ht pt).choose_spec
  let owned (s t : Nat) := P t && decide (f t=s)
  have assigned (t : Nat) (ht : t<n) : (if P t then 1 else 0)≤
      total (fun s=>if owned s t then 1 else 0) m := by
    cases p : P t with
    | false => simp [owned,p,zero]
    | true =>
      have b : (fun s=>if owned s t then 1 else 0)=(fun s=>if s=f t then 1 else 0) := by
        funext s; simp [owned,p,eq_comm]
      rw [b,single,if_pos (spec t ht p).1]
      decide
  have cap (s : Nat) (hs : s<m) : total (fun t=>if owned s t then 1 else 0) n≤
      d*(if E s then 1 else 0) := by
    cases e : E s with
    | false =>
      have b (t : Nat) (ht : t<n) : (if owned s t then 1 else 0)≤0 := by
        by_cases h : owned s t=true
        · obtain ⟨pt,ft⟩ : P t=true ∧ f t=s := by simpa [owned] using h
          have x:=(spec t ht pt).2.1
          rw [ft,e] at x
          contradiction
        · simp [h]
      have bound:=mono _ _ n b
      simpa [zero] using bound
    | true =>
      simp only [Nat.mul_one,if_true]
      apply hit_bound (fun t=>(s-t)/2) (owned s) n d
      · intro t ht h
        obtain ⟨pt,ft⟩ : P t=true ∧ f t=s := by simpa [owned] using h
        have b:=spec t ht pt
        omega
      · intro i j hi hj pi pj same
        obtain ⟨bi,fi⟩ : P i=true ∧ f i=s := by simpa [owned] using pi
        obtain ⟨bj,fj⟩ : P j=true ∧ f j=s := by simpa [owned] using pj
        have si:=spec i hi bi
        have sj:=spec j hj bj
        have ni : i+1≠j := by
          intro eq; have b:=gap i (by omega) bi
          rw [eq,bj] at b
          contradiction
        have nj : j+1≠i := by
          intro eq; have b:=gap j (by omega) bj
          rw [eq,bi] at b
          contradiction
        omega
  have lo:=mono _ _ n assigned
  rw [exchange] at lo
  have hi:=mono _ _ m cap
  have scale (g : Nat → Nat) (k : Nat) : total (fun i=>d*g i) k=d*total g k := by
    induction k with
    | zero => simp [total]
    | succ k ih => simp only [total,ih,Nat.mul_add]
  rw [scale] at hi
  exact Nat.le_trans lo hi

end Rule30WindowSum
#print axioms Rule30WindowSum.separated_forward
