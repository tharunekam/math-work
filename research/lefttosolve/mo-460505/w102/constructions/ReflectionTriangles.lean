prelude
import SimpleSteiner

namespace SimpleSteiner.Reflection

variable {α : Type} (S : System α)

private theorem unoriented {x y z : α} (h : S.join x y = z) :
    S.join y x = z ∧ S.join x z = y ∧ S.join z x = y ∧
    S.join y z = x ∧ S.join z y = x := by
  have hyx := (S.comm y x).trans h
  have hxz : S.join x z = y := h ▸ S.inv x y
  have hyz : S.join y z = x := hyx ▸ S.inv y x
  exact ⟨hyx, hxz, (S.comm z x).trans hxz, hyz, (S.comm z y).trans hyz⟩

/-- Twelve prescribed lines ensure that the triangle hull lies in nine named points.
The names may coincide. The last six equations are a finite obstruction test. -/
theorem hull_covered_of_twelve_joins {a b c d e f g h i : α}
    (eab : S.join a b = d)
    (eac : S.join a c = e)
    (ebc : S.join b c = f)
    (eaf : S.join a f = g)
    (ebe : S.join b e = h)
    (ecd : S.join c d = i)
    (ede : S.join d e = g)
    (edf : S.join d f = h)
    (eef : S.join e f = i)
    (ebg : S.join b g = i)
    (ecg : S.join c g = h)
    (eah : S.join a h = i) :
    ∀ x, Hull S a b c x → x ∈ [a,b,c,d,e,f,g,h,i] := by
  obtain ⟨eba, ead, eda, ebd, edb⟩ := unoriented S eab
  obtain ⟨eca, eae, eea, ece, eec⟩ := unoriented S eac
  obtain ⟨ecb, ebf, efb, ecf, efc⟩ := unoriented S ebc
  obtain ⟨efa, eag, ega, efg, egf⟩ := unoriented S eaf
  obtain ⟨eeb, ebh, ehb, eeh, ehe⟩ := unoriented S ebe
  obtain ⟨edc, eci, eic, edi, eid⟩ := unoriented S ecd
  obtain ⟨eed, edg, egd, eeg, ege⟩ := unoriented S ede
  obtain ⟨efd, edh, ehd, efh, ehf⟩ := unoriented S edf
  obtain ⟨efe, eei, eie, efi, eif⟩ := unoriented S eef
  obtain ⟨egb, ebi, eib, egi, eig⟩ := unoriented S ebg
  obtain ⟨egc, ech, ehc, egh, ehg⟩ := unoriented S ecg
  obtain ⟨eha, eai, eia, ehi, eih⟩ := unoriented S eah
  have closed {x y : α} (hx : x ∈ [a,b,c,d,e,f,g,h,i])
      (hy : y ∈ [a,b,c,d,e,f,g,h,i]) : S.join x y ∈ [a,b,c,d,e,f,g,h,i] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
    rcases hx with hx|hx|hx|hx|hx|hx|hx|hx|hx <;>
      rcases hy with hy|hy|hy|hy|hy|hy|hy|hy|hy <;> rw [hx, hy] <;>
      simp only [S.idem,
        eab, eba, ead, eda, ebd, edb,
        eac, eca, eae, eea, ece, eec,
        ebc, ecb, ebf, efb, ecf, efc,
        eaf, efa, eag, ega, efg, egf,
        ebe, eeb, ebh, ehb, eeh, ehe,
        ecd, edc, eci, eic, edi, eid,
        ede, eed, edg, egd, eeg, ege,
        edf, efd, edh, ehd, efh, ehf,
        eef, efe, eei, eie, efi, eif,
        ebg, egb, ebi, eib, egi, eig,
        ecg, egc, ech, ehc, egh, ehg,
        eah, eha, eai, eia, ehi, eih,
        eq_self, true_or, or_true]
  intro x hx
  induction hx with
  | first => simp
  | second => simp
  | third => simp
  | join _ _ ihx ihy => exact closed ihx ihy

/-- In a distributive Steiner quasigroup every triangle generates at most nine points. -/
theorem distributed_triangle_cover
    (hd : ∀ x y z, S.join x (S.join y z) = S.join (S.join x y) (S.join x z))
    (a b c : α) : ∃ l : List α, l.length = 9 ∧ ∀ x, Hull S a b c x → x ∈ l := by
  let d := S.join a b
  let e := S.join a c
  let f := S.join b c
  let g := S.join a f
  let h := S.join b e
  let i := S.join c d
  refine ⟨[a,b,c,d,e,f,g,h,i], rfl, hull_covered_of_twelve_joins S
    rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact (hd a b c).symm
  · simpa only [d,f,h,e,S.comm b a] using (hd b a c).symm
  · simpa only [e,f,i,d,S.comm c a,S.comm c b] using (hd c a b).symm
  · change S.join b (S.join a (S.join b c)) = S.join c (S.join a b)
    rw [hd b a (S.join b c), S.inv, S.comm b a, S.comm (S.join a b) c]
  · change S.join c (S.join a (S.join b c)) = S.join b (S.join a c)
    rw [hd c a (S.join b c), S.comm b c, S.inv, S.comm c a, S.comm (S.join a c) b]
  · change S.join a (S.join b (S.join a c)) = S.join c (S.join a b)
    rw [hd a b (S.join a c), S.inv, S.comm (S.join a b) c]

theorem not_distributive_of_large_triangle (large : LargePlanes S)
    {a b c : α} (hab : a ≠ b) (hn : ¬ Line S a b c) :
    ¬ (∀ x y z, S.join x (S.join y z) = S.join (S.join x y) (S.join x z)) := by
  intro hd
  obtain ⟨carrier, hlen, hhull⟩ := distributed_triangle_cover S hd a b c
  obtain ⟨xs, hnd, hlong, hgen⟩ := large hab hn
  have hsub : xs ⊆ carrier := fun x hx => hhull x (hgen x hx)
  have hbound := hnd.length_le_of_subset hsub
  omega

end SimpleSteiner.Reflection
