import EnumPalette
import MaskCore

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace EFL11.MaskPalette
open EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore

abbrev R := Nat × Point

def verts (i : Nat) : List Point :=
  let (a,b,c) := E19Enum.fastDecode i
  [pointOf a, pointOf b, pointOf c]

def links (i : Nat) : List (Point × Point) :=
  let (a,b,c) := E19Enum.fastDecode i
  let x := pointOf a
  let y := pointOf b
  let z := pointOf c
  [(x,y),(y,x),(x,z),(z,x),(y,z),(z,y)]

theorem mem_verts (i : Nat) (v : Point) : v ∈ verts i ↔ v ∈ decodeBlock i := by
  rcases eqn : E19Enum.fastDecode i with ⟨a,b,c⟩
  simp [verts, decodeBlock, eqn]

theorem endpoints (i : Nat) (u v : Point) (h : (u,v) ∈ links i) :
    u ∈ decodeBlock i ∧ v ∈ decodeBlock i := by
  rcases eqn : E19Enum.fastDecode i with ⟨a,b,c⟩
  simp [links, eqn] at h
  simp [decodeBlock, eqn]
  grind

private theorem legalCardTable : (List.range 165).all
    (fun i => decide ((decodeBlock i).card = 3)) = true := by
  set_option maxRecDepth 200000 in decide +kernel

theorem legalCard (i : Nat) (hi : i < 165) : (decodeBlock i).card = 3 :=
  of_decide_eq_true (List.all_eq_true.mp legalCardTable i (List.mem_range.mpr hi))

def key (v c : Point) : Nat := 11 * c.val + v.val

theorem key_inj {u v a b : Point} (h : key u a = key v b) : u = v ∧ a = b := by
  unfold key at h
  have hu := u.isLt
  have hv := v.isLt
  constructor <;> apply Fin.ext <;> omega

def useMask (p : R) : Nat := bits ((verts p.1).map fun v => key v p.2)

theorem useBit (p : R) {v : Point} (h : v ∈ decodeBlock p.1) :
    (useMask p).testBit (key v p.2) = true :=
  (bits_spec _ _).mpr (List.mem_map.mpr ⟨v,(mem_verts _ _).mpr h,rfl⟩)

def edgeMask (labels : List Nat) (p : R) : Nat :=
  bits ((links p.1).map fun z => key z.1 (lab labels z.1 + lab labels z.2))

def selfMask (labels : List Nat) : Nat := bits ((List.range 11).map fun i =>
  let v := pointOf i
  key v (lab labels v + lab labels v))

def allowedMask (labels : List Nat) (rows : List R) : Nat :=
  selfMask labels ||| unionWith (edgeMask labels) rows

theorem allowedBit (labels : List Nat) (rows : List R) (v c : Point)
    (h : (allowedMask labels rows).testBit (key v c) = true) :
    c = lab labels v + lab labels v ∨
      ∃ p ∈ rows, ∃ w ∈ decodeBlock p.1, v ∈ decodeBlock p.1 ∧
        c = lab labels v + lab labels w := by
  simp only [allowedMask, Nat.testBit_or, Bool.or_eq_true, unionWith_bit] at h
  rcases h with hs | ⟨p,hp,he⟩
  · obtain ⟨i,_,e⟩ := List.mem_map.mp ((bits_spec _ _).mp hs)
    obtain ⟨hv,hc⟩ := key_inj e
    exact Or.inl (by simpa only [hv] using hc.symm)
  · obtain ⟨⟨a,b⟩,hab,e⟩ := List.mem_map.mp ((bits_spec _ _).mp he)
    obtain ⟨hv,hc⟩ := key_inj e
    obtain ⟨ha,hb⟩ := endpoints _ _ _ hab
    change a = v at hv
    change lab labels a + lab labels b = c at hc
    subst v
    exact Or.inr ⟨p,hp,b,hb,ha,hc.symm⟩

#print axioms allowedBit
end EFL11.MaskPalette
