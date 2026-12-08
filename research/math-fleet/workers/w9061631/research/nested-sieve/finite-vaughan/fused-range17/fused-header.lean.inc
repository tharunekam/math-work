namespace SierpinskiFused

structure Witness where
  r : ℕ
  s : ℕ
  t : ℕ

def modulus (w : Witness) := 5*w.r*w.s*w.t-1

def accepts (n : ℕ) (w : Witness) : Bool :=
  decide (0<w.r ∧ 0<w.s ∧ 0<w.t ∧ modulus w ∣ w.r*n+w.s)

theorem accepts_sound {n : ℕ} {w : Witness} (h : accepts n w=true) :
    SierpinskiVaughan.weighted n := by
  obtain ⟨hr,hs,ht,hit⟩ := of_decide_eq_true h
  exact SierpinskiVaughan.of_congruence hr hs ht hit

def closes (m u : ℕ) (w : Witness) : Bool :=
  accepts (278460*u+1) w && decide (modulus w ∣ w.r*278460*m)

def valid (m old keep : ℕ) (ws : List Witness) : Bool :=
  decide (0<m) && (List.range m).all (fun u =>
    let a := (278460*u+1)%m
    if old.testBit a then (if keep.testBit a then true else ws.any (closes m u)) else true)

theorem tighten {m old keep n : ℕ} {ws : List Witness} (cert : valid m old keep ws=true)
    (base : n%278460=1) (allowed : old.testBit (n%m)=true)
    (missing : ¬SierpinskiVaughan.weighted n) : keep.testBit (n%m)=true := by
  obtain ⟨hm,vs⟩ := Bool.and_eq_true_iff.mp cert
  have pos : 0<m := of_decide_eq_true hm
  let u := (n/278460)%m
  let v := (n/278460)/m
  have form : n=(278460*u+1)+m*(278460*v) := by
    have h₁ := Nat.mod_add_div n 278460
    rw [base] at h₁
    have h₂ : u+m*v=n/278460 := Nat.mod_add_div _ _
    calc
      n = 1+278460*(n/278460) := h₁.symm
      _ = 1+278460*(u+m*v) := by rw [h₂]
      _ = _ := by ring
  have rem : n%m=(278460*u+1)%m := by
    conv_lhs => rw [form]
    rw [Nat.add_mul_mod_self_left]
  cases hkeep : keep.testBit (n%m) with
  | true => rfl
  | false =>
    have row := List.all_eq_true.mp vs u (List.mem_range.mpr (Nat.mod_lt _ pos))
    have hit : ws.any (closes m u)=true := by simpa [←rem,allowed,hkeep] using row
    obtain ⟨w,_,wc⟩ := List.any_eq_true.mp hit
    obtain ⟨w0,wp⟩ := Bool.and_eq_true_iff.mp wc
    obtain ⟨hr,hs,ht,ha⟩ := of_decide_eq_true w0
    have period : modulus w ∣ w.r*278460*m := of_decide_eq_true wp
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := period
    apply (missing (SierpinskiVaughan.of_congruence hr hs ht ?_)).elim
    refine ⟨a+b*v,?_⟩
    calc
      w.r*n+w.s = (w.r*(278460*u+1)+w.s)+(w.r*278460*m)*v := by
        conv_lhs => rw [form]
        ring
      _ = modulus w*(a+b*v) := by rw [ha,hb]; ring

def unpack (arr : Array ℕ) (bits i : ℕ) : ℕ :=
  (((arr[i/32]?).getD 0) >>> (bits*(i%32))) % (1 <<< bits)
