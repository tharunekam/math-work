"""Prepare the checked W114 power-of-two alignment on an isolated ZeroThree.lean."""
import argparse
from pathlib import Path

def once(src,old,new):
    if src.count(old)!=1:
        raise ValueError("Expected exactly one match: "+old)
    return src.replace(old,new)

def patch(src):
    alignment="""private def skipTo (lo v : ℕ) : ℕ :=
  if 4*v < lo then
    let k := ((lo-1)/v).log2
    if 2^k*v < lo then k+1 else 0
  else 0

private lemma skipTo_le {lo v j : ℕ} (hlo : lo ≤ 2^j*v) : skipTo lo v ≤ j := by
  unfold skipTo
  split
  · dsimp only
    split
    · rename_i hcert
      by_contra h
      have hj : j ≤ ((lo-1)/v).log2 := by omega
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hj
      have hmul := Nat.mul_le_mul_right v hpow
      omega
    · exact Nat.zero_le _
  · exact Nat.zero_le _

private lemma splitShift {k j : ℕ} (h : k ≤ j) (v : ℕ) :
    2^j*v = 2^(j-k)*(2^k*v) := by
  rw [←Nat.mul_assoc, ←Nat.pow_add, Nat.sub_add_cancel h]

"""
    charge="""private def checkChargeFrom (z H M2 s v : ℕ) : Bool :=
  let k := skipTo (z+1) v
  checkChargeLoop z H M2 s 128 (2^k*v)

"""
    child="""private def genChildrenFrom (b z : ℕ) (vs : List ℕ) (D2 v : ℕ)
    (acc : List (ℕ × ℕ × List ℕ)) : List (ℕ × ℕ × List ℕ) :=
  let k := skipTo (b+2) v
  genChildrenLoop b z vs 128 (2^k*D2) (2^k*v) acc

"""
    charge_proof="""private lemma checkChargeFrom_sound {z H M2 s v : ℕ}
    (hv : 2 ≤ v) (hok : checkChargeFrom z H M2 s v = true) (j : ℕ) :
    let q := 2^j*v-1
    z ≤ q → q ≤ H → q.Prime → M2 ≤ s*(q-1) := by
  intro q hlo hhi hp
  have hpos : 0 < 2^j*v := Nat.mul_pos (by positivity) (by omega)
  let k := skipTo (z+1) v
  have hk : k ≤ j := skipTo_le (by dsimp only [q] at hlo; omega)
  have hv' : 2 ≤ 2^k*v := hv.trans (Nat.le_mul_of_pos_left v Nat.one_le_two_pow)
  dsimp only [q] at hlo hhi hp ⊢
  rw [splitShift hk v] at hlo hhi hp ⊢
  exact checkChargeLoop_sound (fuel := 128) (v := 2^k*v) hv' hok (j-k) hlo hhi hp

"""
    child_proof="""private lemma genChildrenFrom_complete {b z : ℕ} {vs : List ℕ} {D2 v j : ℕ}
    {acc : List (ℕ × ℕ × List ℕ)} (hj : j < 128) :
    let y := 2^j*v-1
    b < y → y < z → y.Prime → y ∉ ({23,137,547} : Finset ℕ) →
    (y,2^j*D2,y::vs) ∈ genChildrenFrom b z vs D2 v acc := by
  intro y hlo hhi hp he
  let k := skipTo (b+2) v
  have hk : k ≤ j := skipTo_le (by dsimp only [y] at hlo; omega)
  dsimp only [y] at hlo hhi hp he ⊢
  rw [splitShift hk v] at hlo hhi hp he ⊢
  rw [splitShift hk D2]
  exact genChildrenLoop_complete (fuel := 128) (v := 2^k*v) (D2 := 2^k*D2)
    (j := j-k) (by omega) hlo hhi hp he

"""
    src=once(src,"private def checkChargeLoop",alignment+"private def checkChargeLoop")
    src=once(src,"private def checkChargesRec",charge+"private def checkChargesRec")
    src=once(src,"(checkChargeLoop z H M2 s 128 (Nat.mul 2 p))","(checkChargeFrom z H M2 s (Nat.mul 2 p))")
    src=once(src,"private def genChildrenRec",child+"private def genChildrenRec")
    src=once(src,"genChildrenLoop b z vs 128 (Nat.mul 2 D) (Nat.mul 2 p) acc","genChildrenFrom b z vs (Nat.mul 2 D) (Nat.mul 2 p) acc")
    src=once(src,"private lemma checkChargesRec_sound",charge_proof+"private lemma checkChargesRec_sound")
    src=once(src,"exact checkChargeLoop_sound (by omega) hok j hqz hqH hqp",
             "exact checkChargeFrom_sound (by omega) hok j hqz hqH hqp")
    src=once(src,"private lemma mem_genChildrenRec_of_mem",child_proof+"private lemma mem_genChildrenRec_of_mem")
    src=once(src,"exact genChildrenLoop_complete hj128 hby hyz hyp hyex",
             "exact genChildrenFrom_complete hj128 hby hyz hyp hyex")
    return src

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("source",type=Path)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    args.output.write_text(patch(args.source.read_text()))
