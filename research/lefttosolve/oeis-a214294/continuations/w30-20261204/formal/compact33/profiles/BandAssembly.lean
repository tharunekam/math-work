import BandDecode

set_option maxHeartbeats 150000


/-! Transfer a physical cap through the two staged interface products with exact hole counts. -/
namespace CapDP.BandAssembly
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.SymbolicImage CapDP.BandProduct CapDP.UpperChart

structure Languages where
  child : Children
  nine : Nat → Nat
  eleven : Nat → Nat
  sixteen : Nat → Nat

def Product (t : Languages) (h src dst debt : Nat) : Prop :=
  check t.child t.child h 33 0 src dst ⟨0,0⟩ debt=true

structure Checked (t : Languages) : Prop where
  dead : ∀ d, t.child 0 d=0
  two40 : Product t 2 (t.nine 4) 0 0
  two41 : Product t 2 (t.nine 4) (t.eleven 5) 1
  two42 : Product t 2 (t.nine 4) (t.eleven 6) 2
  two50 : Product t 2 (t.nine 5) (t.eleven 5) 0
  two51 : Product t 2 (t.nine 5) (t.eleven 6) 1
  two60 : Product t 2 (t.nine 6) (t.eleven 6) 0
  five50 : Product t 5 (t.eleven 5) (t.sixteen 5) 0
  five51 : Product t 5 (t.eleven 5) (t.sixteen 6) 1
  five60 : Product t 5 (t.eleven 6) (t.sixteen 6) 0

def Physical (t : Languages) (F : Family) (h root : Nat) : Prop :=
  Reads t.child root (maskWord F h 33 0)

theorem transfer {t : Languages} (cert : Checked t) {F : Family} (valid : IsPacking 33 F)
    {lo h src dst debt : Nat} (inside : lo+h≤31) (step : Product t h src dst debt)
    (charge : debt=(bandHoles F lo (lo+h)).card) :
    Physical t F lo src → Physical t F (lo+h) dst :=
  physical_inclusion valid lo h inside t.child t.child cert.dead src dst debt step charge

private theorem two_cases {a b : Nat} (lower : 4≤a) (high : a+b≤6) :
    (a=4 ∧ b=0) ∨ (a=4 ∧ b=1) ∨ (a=4 ∧ b=2) ∨
    (a=5 ∧ b=0) ∨ (a=5 ∧ b=1) ∨ (a=6 ∧ b=0) := by omega

private theorem five_cases {a b : Nat} (lower : 5≤a) (high : a+b≤6) :
    (a=5 ∧ b=0) ∨ (a=5 ∧ b=1) ∨ (a=6 ∧ b=0) := by omega

theorem reach_eleven {t : Languages} (cert : Checked t) {F : Family} (valid : IsPacking 33 F)
    {a b n : Nat} (lower : 4≤a) (high : n≤6) (sum : a+b=n)
    (debt : b=(bandHoles F 9 11).card) (prior : Physical t F 9 (t.nine a)) :
    5≤n ∧ Physical t F 11 (t.eleven n) := by
  subst n
  rcases two_cases lower high with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have bad : Physical t F 11 0 := transfer cert valid (lo:=9) (by decide) cert.two40 debt prior
    exact (dead_rejects t.child cert.dead _ bad).elim
  · exact ⟨by decide,transfer cert valid (lo:=9) (by decide) cert.two41 debt prior⟩
  · exact ⟨by decide,transfer cert valid (lo:=9) (by decide) cert.two42 debt prior⟩
  · exact ⟨by decide,transfer cert valid (lo:=9) (by decide) cert.two50 debt prior⟩
  · exact ⟨by decide,transfer cert valid (lo:=9) (by decide) cert.two51 debt prior⟩
  · exact ⟨by decide,transfer cert valid (lo:=9) (by decide) cert.two60 debt prior⟩

theorem reach_sixteen {t : Languages} (cert : Checked t) {F : Family} (valid : IsPacking 33 F)
    {a b n : Nat} (lower : 5≤a) (high : n≤6) (sum : a+b=n)
    (debt : b=(bandHoles F 11 16).card) (prior : Physical t F 11 (t.eleven a)) :
    Physical t F 16 (t.sixteen n) := by
  subst n
  rcases five_cases lower high with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact transfer cert valid (lo:=11) (by decide) cert.five50 debt prior
  · exact transfer cert valid (lo:=11) (by decide) cert.five51 debt prior
  · exact transfer cert valid (lo:=11) (by decide) cert.five60 debt prior

theorem staged_cap {t : Languages} (cert : Checked t) {F : Family} (valid : IsPacking 33 F)
    (lower : 4≤(prefixHoles F 9).card) (cap : (prefixHoles F 16).card≤6)
    (prior : Physical t F 9 (t.nine (prefixHoles F 9).card)) :
    5≤(prefixHoles F 16).card ∧ Physical t F 16 (t.sixteen (prefixHoles F 16).card) := by
  have a := prefix_card F (show 9≤11 by decide)
  have b := prefix_card F (show 11≤16 by decide)
  have mid := reach_eleven cert valid lower (Nat.le_trans (Nat.le.intro b) cap) a rfl prior
  exact ⟨Nat.le_trans mid.1 (Nat.le.intro b), reach_sixteen cert valid mid.1 cap b rfl mid.2⟩

theorem staged_interface {t : Languages} (cert : Checked t) {F : Family} (valid : IsPacking 33 F)
    (lower : 4≤(prefixHoles F 9).card) (cap : (prefixHoles F 16).card≤6)
    (prior : Physical t F 9 (t.nine (prefixHoles F 9).card)) :
    ∃ word, Reads t.child (t.sixteen (prefixHoles F 16).card) word ∧
      CapDP.InterfaceProjection.maskColumns F 16 33 0=word.map (decodeColumn 16) :=
  ⟨_, (staged_cap cert valid lower cap prior).2,(decode_word F 16 33 0).symm⟩

end CapDP.BandAssembly
