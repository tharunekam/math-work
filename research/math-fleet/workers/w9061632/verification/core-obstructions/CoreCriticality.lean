module
public import CoreDeletionCode

public section
namespace E19Obstruction

/-- A coloring witness assigns a single color to every distinct line mask. -/
private def readColor {k : Nat} (fallback : Fin k) : List (Nat × Fin k) → Nat → Fin k
  | [], _ => fallback
  | (b,c)::tail, a => if a = b then c else readColor fallback tail a

private theorem readColor_eq {k : Nat} (fallback : Fin k) (zs : List (Nat × Fin k))
    (distinct : (zs.map Prod.fst).Nodup) (p : Nat × Fin k) (hp : p ∈ zs) :
    readColor fallback zs p.1 = p.2 := by
  induction zs with
  | nil => simp at hp
  | cons a zs ih =>
    obtain ⟨a,c⟩ := a
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp hp with eq | tail
    · subst p
      simp [readColor]
    · have mem : p.1 ∈ zs.map Prod.fst := List.mem_map.mpr ⟨p, tail, rfl⟩
      have ne : p.1 ≠ a := fun eq => fresh (eq ▸ mem)
      simpa [readColor,ne] using ih rest tail

/-- Convert a collection of colored rows into a coloring function on masks. -/
theorem coloring_of_witness {k : Nat} (fallback : Fin k) (r : List Nat) (distinct : r.Nodup)
    (w : ∃ zs : List (Nat × Fin k), zs.map Prod.fst = r ∧
      zs.Pairwise (fun a b => a.2 = b.2 → a.1 &&& b.1 = 0)) :
    ∃ paint : Nat → Fin k, r.Pairwise fun a b => paint a = paint b → a &&& b = 0 := by
  obtain ⟨zs, rfl, proper⟩ := w
  refine ⟨readColor fallback zs, List.pairwise_map.mpr ?_⟩
  exact proper.imp_of_mem fun ha hb h eq => h
    ((readColor_eq fallback zs distinct _ ha).symm.trans
      (eq.trans (readColor_eq fallback zs distinct _ hb)))

/-- Reintroduce one deleted line in a fresh sixth color. -/
theorem six_colors_of_head_deletion (a : Nat) (r : List Nat) (distinct : (a :: r).Nodup)
    (w : ∃ zs : List (Nat × Fin 5), zs.map Prod.fst = r ∧
      zs.Pairwise (fun p q => p.2 = q.2 → p.1 &&& q.1 = 0)) :
    ∃ paint : Nat → Fin 6, (a :: r).Pairwise fun x y => paint x = paint y → x &&& y = 0 := by
  obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
  obtain ⟨f, good⟩ := coloring_of_witness 0 r tailDistinct w
  let paint (x : Nat) : Fin 6 := if x = a then Fin.last 5 else (f x).castSucc
  refine ⟨paint, List.pairwise_cons.mpr ⟨?_,?_⟩⟩
  · intro b hb eq
    have ne : b ≠ a := fun e => fresh (e ▸ hb)
    have vals := congrArg Fin.val eq
    simp [paint,ne,Fin.last,Fin.castSucc] at vals
    have small := (f b).isLt
    omega
  · exact good.imp_of_mem fun hx hy h eq => h (Fin.castSucc_inj.mp
      (by simpa [paint,show _ ≠ a from fun e => fresh (e ▸ hx),
        show _ ≠ a from fun e => fresh (e ▸ hy)] using eq))

#print axioms coloring_of_witness
#print axioms six_colors_of_head_deletion
end E19Obstruction
