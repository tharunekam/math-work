import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/- The finite outcome uses consecutive triples. The following implications construct the finsets
   required by Paulo Geyer’s canonical reductions, including both endpoint conditions. -/

namespace W40Coloring

abbrev Point := Fin 16
abbrev Coloring := Point → Point → Point → Bool

def Packet (h : Coloring) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)

def Outcome (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

end W40Coloring

namespace W386Bridge
open W40Coloring

private abbrev On (g : Coloring) (t : Bool) (s : Finset Point) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → g x y z = t


private abbrev Row (g : Coloring) (t : Bool) (a : Point) (s : Finset Point) : Prop :=
  ∀ y ∈ s, ∀ z ∈ s, y < z → g a y z = t

private theorem all_single {p : Point → Prop} {a : Point} (h : p a) :
    ∀ u ∈ ({a} : Finset Point), p u := by
  intro u hu
  rw [Finset.mem_singleton] at hu
  exact hu.symm ▸ h

private theorem all_cons {p : Point → Prop} {a : Point} {s : Finset Point}
    (ha : p a) (hs : ∀ u ∈ s, p u) : ∀ u ∈ insert a s, p u := by
  intro u hu
  rcases Finset.mem_insert.mp hu with e | mem
  · exact e.symm ▸ ha
  · exact hs u mem

private theorem row_single {g : Coloring} {t : Bool} {a b : Point} : Row g t a {b} := by
  intro y hy z hz yz
  rw [Finset.mem_singleton] at hy hz
  exact False.elim ((ne_of_lt yz) (hy.trans hz.symm))

private theorem on_single {g : Coloring} {t : Bool} {a : Point} : On g t {a} := by
  intro x hx y hy z hz xy yz
  rw [Finset.mem_singleton] at hx hy
  exact False.elim ((ne_of_lt xy) (hx.trans hy.symm))

private theorem row_cons {g : Coloring} {t : Bool} {a b : Point} {s : Finset Point}
    (low : ∀ z ∈ s, b < z) (values : ∀ z ∈ s, g a b z = t) (tail : Row g t a s) :
    Row g t a (insert b s) := by
  intro y hy z hz yz
  rcases Finset.mem_insert.mp hy with ey | ys
  · subst y
    exact values z ((Finset.mem_insert.mp hz).resolve_left (ne_of_gt yz))
  · have nz : z ≠ b := (ne_of_gt ((low y ys).trans yz))
    exact tail y ys z ((Finset.mem_insert.mp hz).resolve_left nz) yz

private theorem on_cons {g : Coloring} {t : Bool} {a : Point} {s : Finset Point}
    (low : ∀ z ∈ s, a < z) (row : Row g t a s) (tail : On g t s) : On g t (insert a s) := by
  intro x hx y hy z hz xy yz
  rcases Finset.mem_insert.mp hx with ex | xs
  · subst x
    exact row y ((Finset.mem_insert.mp hy).resolve_left (ne_of_gt xy))
      z ((Finset.mem_insert.mp hz).resolve_left (ne_of_gt (xy.trans yz))) yz
  · have ay := (low x xs).trans xy
    exact tail x xs y ((Finset.mem_insert.mp hy).resolve_left (ne_of_gt ay))
      z ((Finset.mem_insert.mp hz).resolve_left (ne_of_gt (ay.trans yz))) xy yz

private theorem spread {g : Coloring} (hp : Packet g) {t : Bool} {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (left : g a b c = t) (right : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  · exact ⟨h.symm.trans left, k.symm.trans (h.symm.trans left)⟩
  · exact ⟨h.symm.trans left, k.trans right⟩
  · exact ⟨h.trans (k.trans right), k.trans right⟩

private theorem card3 {a b c : Point} (ab : a < b) (bc : b < c) :
    ({a, b, c} : Finset Point).card = 3 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne]

set_option maxHeartbeats 1200000 in
private theorem on3 {g : Coloring} {t : Bool} {a b c : Point}
    (ab : a < b) (bc : b < c)
    (sabc : g a b c = t) : On g t ({a, b, c} : Finset Point) := by
  have lowb : ∀ z ∈ ({c} : Finset Point), b < z := (all_single bc)
  have lowa : ∀ z ∈ ({b,c} : Finset Point), a < z := (all_cons ab (all_single (ab.trans bc)))
  have rowb : Row g t b {c} := row_single
  have onb : On g t {b,c} := on_cons lowb rowb on_single
  have rowa : Row g t a {b,c} := (row_cons lowb (all_single sabc) row_single)
  exact on_cons lowa rowa onb

private theorem card4 {a b c d : Point} (ab : a < b) (bc : b < c) (cd : c < d) :
    ({a, b, c, d} : Finset Point).card = 4 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne]

set_option maxHeartbeats 1200000 in
private theorem on4 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (sabc : g a b c = t)
    (sbcd : g b c d = t) : On g t ({a, b, c, d} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  have lowc : ∀ z ∈ ({d} : Finset Point), c < z := (all_single cd)
  have lowb : ∀ z ∈ ({c,d} : Finset Point), b < z := (all_cons bc (all_single (bc.trans cd)))
  have lowa : ∀ z ∈ ({b,c,d} : Finset Point), a < z := (all_cons ab (all_cons (ab.trans bc) (all_single ((ab.trans bc).trans cd))))
  have rowc : Row g t c {d} := row_single
  have onc : On g t {c,d} := on_cons lowc rowc on_single
  have rowb : Row g t b {c,d} := (row_cons lowc (all_single sbcd) row_single)
  have onb : On g t {b,c,d} := on_cons lowb rowb onc
  have rowa : Row g t a {b,c,d} := (row_cons lowb (all_cons sabc (all_single sabd)) (row_cons lowc (all_single sacd) row_single))
  exact on_cons lowa rowa onb

private theorem card5 {a b c d e : Point} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) :
    ({a, b, c, d, e} : Finset Point).card = 5 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne, (((ab.trans bc).trans cd).trans de).ne, ((bc.trans cd).trans de).ne, (cd.trans de).ne, de.ne]

set_option maxHeartbeats 1200000 in
private theorem on5 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d e : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (sabc : g a b c = t)
    (sbcd : g b c d = t)
    (scde : g c d e = t) : On g t ({a, b, c, d, e} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  obtain ⟨sbce, sbde⟩ := spread hp bc cd de sbcd scde
  obtain ⟨sabe, sace⟩ := spread hp ab bc (cd.trans de) sabc sbce
  have sade := (spread hp (ab.trans bc) cd de sacd scde).2
  have lowd : ∀ z ∈ ({e} : Finset Point), d < z := (all_single de)
  have lowc : ∀ z ∈ ({d,e} : Finset Point), c < z := (all_cons cd (all_single (cd.trans de)))
  have lowb : ∀ z ∈ ({c,d,e} : Finset Point), b < z := (all_cons bc (all_cons (bc.trans cd) (all_single ((bc.trans cd).trans de))))
  have lowa : ∀ z ∈ ({b,c,d,e} : Finset Point), a < z := (all_cons ab (all_cons (ab.trans bc) (all_cons ((ab.trans bc).trans cd) (all_single (((ab.trans bc).trans cd).trans de)))))
  have rowd : Row g t d {e} := row_single
  have ond : On g t {d,e} := on_cons lowd rowd on_single
  have rowc : Row g t c {d,e} := (row_cons lowd (all_single scde) row_single)
  have onc : On g t {c,d,e} := on_cons lowc rowc ond
  have rowb : Row g t b {c,d,e} := (row_cons lowc (all_cons sbcd (all_single sbce)) (row_cons lowd (all_single sbde) row_single))
  have onb : On g t {b,c,d,e} := on_cons lowb rowb onc
  have rowa : Row g t a {b,c,d,e} := (row_cons lowb (all_cons sabc (all_cons sabd (all_single sabe))) (row_cons lowc (all_cons sacd (all_single sace)) (row_cons lowd (all_single sade) row_single)))
  exact on_cons lowa rowa onb

private theorem card6 {a b c d e f : Point} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) :
    ({a, b, c, d, e, f} : Finset Point).card = 6 := by
  simp [Finset.card_insert_of_notMem, ab.ne, (ab.trans bc).ne, bc.ne, ((ab.trans bc).trans cd).ne, (bc.trans cd).ne, cd.ne, (((ab.trans bc).trans cd).trans de).ne, ((bc.trans cd).trans de).ne, (cd.trans de).ne, de.ne, ((((ab.trans bc).trans cd).trans de).trans ef).ne, (((bc.trans cd).trans de).trans ef).ne, ((cd.trans de).trans ef).ne, (de.trans ef).ne, ef.ne]

set_option maxHeartbeats 1200000 in
private theorem on6 {g : Coloring} (hp : Packet g) {t : Bool} {a b c d e f : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (sabc : g a b c = t)
    (sbcd : g b c d = t)
    (scde : g c d e = t)
    (sdef : g d e f = t) : On g t ({a, b, c, d, e, f} : Finset Point) := by
  obtain ⟨sabd, sacd⟩ := spread hp ab bc cd sabc sbcd
  obtain ⟨sbce, sbde⟩ := spread hp bc cd de sbcd scde
  obtain ⟨scdf, scef⟩ := spread hp cd de ef scde sdef
  obtain ⟨sabe, sace⟩ := spread hp ab bc (cd.trans de) sabc sbce
  have sade := (spread hp (ab.trans bc) cd de sacd scde).2
  obtain ⟨sbcf, sbdf⟩ := spread hp bc cd (de.trans ef) sbcd scdf
  have sbef := (spread hp (bc.trans cd) de ef sbde sdef).2
  obtain ⟨sabf, sacf⟩ := spread hp ab bc ((cd.trans de).trans ef) sabc sbcf
  have sadf := (spread hp (ab.trans bc) cd (de.trans ef) sacd scdf).2
  have saef := (spread hp ((ab.trans bc).trans cd) de ef sade sdef).2
  have lowe : ∀ z ∈ ({f} : Finset Point), e < z := (all_single ef)
  have lowd : ∀ z ∈ ({e,f} : Finset Point), d < z := (all_cons de (all_single (de.trans ef)))
  have lowc : ∀ z ∈ ({d,e,f} : Finset Point), c < z := (all_cons cd (all_cons (cd.trans de) (all_single ((cd.trans de).trans ef))))
  have lowb : ∀ z ∈ ({c,d,e,f} : Finset Point), b < z := (all_cons bc (all_cons (bc.trans cd) (all_cons ((bc.trans cd).trans de) (all_single (((bc.trans cd).trans de).trans ef)))))
  have lowa : ∀ z ∈ ({b,c,d,e,f} : Finset Point), a < z := (all_cons ab (all_cons (ab.trans bc) (all_cons ((ab.trans bc).trans cd) (all_cons (((ab.trans bc).trans cd).trans de) (all_single ((((ab.trans bc).trans cd).trans de).trans ef))))))
  have rowe : Row g t e {f} := row_single
  have one : On g t {e,f} := on_cons lowe rowe on_single
  have rowd : Row g t d {e,f} := (row_cons lowe (all_single sdef) row_single)
  have ond : On g t {d,e,f} := on_cons lowd rowd one
  have rowc : Row g t c {d,e,f} := (row_cons lowd (all_cons scde (all_single scdf)) (row_cons lowe (all_single scef) row_single))
  have onc : On g t {c,d,e,f} := on_cons lowc rowc ond
  have rowb : Row g t b {c,d,e,f} := (row_cons lowc (all_cons sbcd (all_cons sbce (all_single sbcf))) (row_cons lowd (all_cons sbde (all_single sbdf)) (row_cons lowe (all_single sbef) row_single)))
  have onb : On g t {b,c,d,e,f} := on_cons lowb rowb onc
  have rowa : Row g t a {b,c,d,e,f} := (row_cons lowb (all_cons sabc (all_cons sabd (all_cons sabe (all_single sabf)))) (row_cons lowc (all_cons sacd (all_cons sace (all_single sacf))) (row_cons lowd (all_cons sade (all_single sadf)) (row_cons lowe (all_single saef) row_single))))
  exact on_cons lowa rowa onb

private abbrev Mono (g : Coloring) (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t

private abbrev Chain (g : Coloring) (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t

private abbrev Joined (g : Coloring) (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    Chain g A false ∧ Chain g B true ∧ A.card = n ∧ B.card = m

private theorem resultOfOutcome {g : Coloring} (hp : Packet g)
    (no5 : ¬ Mono g true 5) (no6 : ¬ Mono g false 6)
    (out : Outcome g) : Joined g 4 4 ∨ Joined g 5 3 := by
  rcases out with h | h | h | h
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,s1,s2,s3⟩ := h
    exact False.elim (no5 ⟨{a,b,c,d,e}, card5 ab bc cd de,
      on5 hp ab bc cd de s1 s2 s3⟩)
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,s1,s2,s3,s4⟩ := h
    exact False.elim (no6 ⟨{a,b,c,d,e,f}, card6 ab bc cd de ef,
      on6 hp ab bc cd de ef s1 s2 s3 s4⟩)
  · obtain ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,haxy,hxyb,hauv,huvb⟩ := h
    apply Or.inl
    refine ⟨a,b,{a,u,v,b},{a,x,y,b},ax.trans (xy.trans yb),
      by simp, by simp, by simp, by simp, ?_, ?_, ?_, card4 au uv vb, card4 ax xy yb⟩
    · intro q hq
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> constructor <;>
        first | exact le_rfl | exact (ax.trans (xy.trans yb)).le | exact au.le | exact (uv.trans vb).le | exact (au.trans uv).le | exact vb.le | exact ax.le | exact (xy.trans yb).le | exact (ax.trans xy).le | exact yb.le
    · intro i hi j hj k hk ij jk _
      exact on4 hp au uv vb hauv huvb i hi j hj k hk ij jk
    · intro i hi j hj k hk ij jk _
      exact on4 hp ax xy yb haxy hxyb i hi j hj k hk ij jk
  · obtain ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,haxb,hauv,huvw,hvwb⟩ := h
    apply Or.inr
    refine ⟨a,b,{a,u,v,w,b},{a,x,b},ax.trans xb,
      by simp, by simp, by simp, by simp, ?_, ?_, ?_, card5 au uv vw wb, card3 ax xb⟩
    · intro q hq
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> constructor <;>
        first | exact le_rfl | exact (ax.trans xb).le | exact au.le | exact (uv.trans (vw.trans wb)).le | exact (au.trans uv).le | exact (vw.trans wb).le | exact (au.trans (uv.trans vw)).le | exact wb.le | exact ax.le | exact xb.le
    · intro i hi j hj k hk ij jk _
      exact on5 hp au uv vw wb hauv huvw hvwb i hi j hj k hk ij jk
    · intro i hi j hj k hk ij jk _
      exact on3 ax xb haxb i hi j hj k hk ij jk

theorem forParent
    (solve : ∀ g : Coloring, Packet g →
      (g 6 7 8 = true ∧ g 7 8 9 = true) → Outcome g) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro g
  dsimp only
  intro hp no5 _ no6 base
  exact resultOfOutcome hp no5 no6 (solve g hp base)

theorem forCase1
    (solve : ∀ g : Coloring, Packet g →
      (g 6 7 8 = true ∧ g 7 8 9 = true) →
      (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = false ∧ g 11 12 13 = false) → Outcome g) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro g
  dsimp only
  intro hp no5 _ no6 base outer
  exact resultOfOutcome hp no5 no6 (solve g hp base outer)

theorem forCase2
    (solve : ∀ g : Coloring, Packet g →
      (g 6 7 8 = true ∧ g 7 8 9 = true) →
      (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = false ∧ g 11 12 13 = true) → Outcome g) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro g
  dsimp only
  intro hp no5 _ no6 base outer
  exact resultOfOutcome hp no5 no6 (solve g hp base outer)

theorem forCase3
    (solve : ∀ g : Coloring, Packet g →
      (g 6 7 8 = true ∧ g 7 8 9 = true) →
      (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true) → Outcome g) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro g
  dsimp only
  intro hp no5 _ no6 base outer
  exact resultOfOutcome hp no5 no6 (solve g hp base outer)

end W386Bridge
