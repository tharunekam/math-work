import supplier_candidates

namespace SupplierChain

def Step (q p : Nat) : Prop := 2*(q-1) ≤ p-1 ∧
  (q=8191 → p=262111 ∨ 1048447≤p) ∧
  (q=262111 → p=524221 ∨ 9500000000≤p) ∧
  (q=524221 → 1375555903≤p)

def Path : List Nat → Prop
  | [] | [_] => True
  | p::q::xs => Step p q ∧ Path (q::xs)

theorem step_of_table {p k : Nat} (i : Fin 5) (eqp : p+1=k*Supplier8191.child i)
    (ok : 36258≤k ∨ p ∈ Supplier8191.candidates i)
    (hgap : 2*(Supplier8191.child i-1)≤p-1) : Step (Supplier8191.child i) p := by
  have cases5 : ∀ t : Fin 5, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by decide
  refine ⟨hgap,?_⟩
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl
  · have v : Supplier8191.child (0 : Fin 5) = 8191 := by decide
    rw [v] at eqp ⊢
    change 36258≤k ∨ p ∈ [262111, 1048447, 27538141] at ok
    simp at ok ⊢
    omega
  · have v : Supplier8191.child (1 : Fin 5) = 262111 := by decide
    rw [v] at eqp ⊢
    change 36258≤k ∨ p ∈ [524221] at ok
    simp at ok ⊢
    omega
  · have v : Supplier8191.child (2 : Fin 5) = 524221 := by decide
    rw [v] at eqp ⊢
    change 36258≤k ∨ p ∈ [1375555903, 1762431001, 14095254247] at ok
    simp at ok ⊢
    omega
  · have v : Supplier8191.child (3 : Fin 5) = 1048447 := by decide
    rw [v] at eqp ⊢
    simp
  · have v : Supplier8191.child (4 : Fin 5) = 2096893 := by decide
    rw [v] at eqp ⊢
    simp

private theorem geometric (xs : List Nat) (L : Nat) (w : Nat → Nat) (p : Nat)
    (path : Path (p::xs)) (big : ∀ t∈p::xs,1<t)
    (ew : ∀ t∈p::xs,(t-1)*w t=L) : ((p::xs).map w).sum ≤ 2*w p := by
  induction xs generalizing p with
  | nil => simp; omega
  | cons q qs ih =>
    have h := ih q path.2 (fun t ht => big t (List.mem_cons_of_mem _ ht))
      (fun t ht => ew t (List.mem_cons_of_mem _ ht))
    have ratio : 2*w q≤w p := by
      apply Nat.le_of_mul_le_mul_left (c:=p-1) _ (by have := big p (by simp); omega)
      calc (p-1)*(2*w q) = (2*(p-1))*w q := by ac_rfl
           _ ≤ (q-1)*w q := Nat.mul_le_mul_right _ path.1.1
           _ = L := ew q (by simp)
           _ = (p-1)*w p := (ew p (by simp)).symm
    change w p+((q::qs).map w).sum ≤ 2*w p
    omega

private theorem after_min (prev floor L : Nat) (w : Nat → Nat) (xs : List Nat)
    (path : Path (prev::xs)) (big : ∀ t∈xs,1<t) (ew : ∀ t∈xs,(t-1)*w t=L)
    (hd : ∀ q qs, xs=q::qs → floor≤q) : (floor-1)*(xs.map w).sum ≤2*L := by
  cases xs with
  | nil => simp
  | cons p ps =>
    calc
      (floor-1)*((p::ps).map w).sum ≤ (p-1)*(2*w p) :=
        Nat.mul_le_mul (Nat.sub_le_sub_right (hd p ps rfl) 1) (geometric ps L w p path.2 big ew)
      _ = 2*((p-1)*w p) := by ac_rfl
      _ = _ := by rw [ew p (by simp)]

/-- The mass of the ordinary supplier chain strictly above 8191 is bounded
by 5725 parts per billion, using the sharp small-multiplier classification. -/
theorem mass (xs : List Nat) (L : Nat) (w : Nat → Nat)
    (path : Path (8191::xs)) (big : ∀ t∈xs,1<t) (ew : ∀ t∈xs,(t-1)*w t=L) :
    10^9*(xs.map w).sum ≤ 5725*L := by
  cases xs with
  | nil => simp
  | cons p ps =>
    rcases path.1.2.1 rfl with rfl | pbig
    · have w1 := ew 262111 (by simp)
      have big' (t : Nat) (ht : t∈ps) := big t (List.mem_cons_of_mem _ ht)
      have ew' (t : Nat) (ht : t∈ps) := ew t (List.mem_cons_of_mem _ ht)
      cases ps with
      | nil => simp; omega
      | cons r rs =>
        rcases path.2.1.2.2.1 rfl with rfl | rbig
        · have w2 := ew' 524221 (by simp)
          have hd (s : Nat) (ss : List Nat) (eq : rs=s::ss) : 1375555903≤s := by
            subst rs
            exact path.2.2.1.2.2.2 rfl
          have tail := after_min 524221 1375555903 L w rs path.2.2
            (fun t ht => big' t (List.mem_cons_of_mem _ ht))
            (fun t ht => ew' t (List.mem_cons_of_mem _ ht)) hd
          simp only [List.map_cons,List.sum_cons]
          omega
        · have tail := after_min 262111 9500000000 L w (r::rs) path.2 big' ew'
            (fun q qs eq => (List.cons.inj eq).1 ▸ rbig)
          simp only [List.map_cons,List.sum_cons] at tail ⊢
          omega
    · have total := after_min 8191 1048447 L w (p::ps) path big ew
        (fun q qs eq => (List.cons.inj eq).1 ▸ pbig)
      omega

end SupplierChain
