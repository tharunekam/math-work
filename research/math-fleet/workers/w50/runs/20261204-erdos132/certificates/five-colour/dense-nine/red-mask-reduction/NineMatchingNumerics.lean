import NineMatchingSystem
import NineMaskEncoding

namespace Erdos132.NineMatchingNumerics
open Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.FiveColourRejection
open Erdos132.NineExteriorGeometry Erdos132.NineMatchingSystem Erdos132.NineMatchingRows
open Erdos132.NinePhysicalWeights Erdos132.NineHistogram Erdos132.DoubleMatchingCover
open Erdos132.RedMask Erdos132.NineMaskEncoding

theorem row (root : Nat) {d : Colouring 9 5} (e : Embedding (board 6 root) d) (s : System e)
    (u : Fin 9) (fresh : Fresh e u) :
    (radialProfile 6 (radial e u)).red=1 ∧ (radialProfile 6 (radial e u)).blue≤1 ∧
    ((oldCounts 6 root).blue≠0 ∨ (radialProfile 6 (radial e u)).blue=1) := by
  have blueUnique (i j : Fin 6) (a : digit5 (radial e u) i.val=3) (b : digit5 (radial e u) j.val=3) : i=j := by
    rw [red_digit] at a b
    apply e.site.injective
    apply s.same 3 (Or.inl rfl) u (e.site i) (e.site j) (Ne.symm (fresh i)) (Ne.symm (fresh j))
    · exact (col_comm e _ _).trans a
    · exact (col_comm e _ _).trans b
  have redUnique : ∃!i : Fin 6,digit5 (radial e u) i.val=4 := by
    simpa only [red_digit] using s.red u fresh
  refine ⟨once 6 _ 4 redUnique,at_most_one 6 _ 3 blueUnique,?_⟩
  by_cases old : (oldCounts 6 root).blue=0
  · obtain ⟨i,hit⟩ := s.blue old u fresh
    have h : digit5 (radial e u) i.val=3 := (red_digit e u i).trans hit
    exact Or.inr (once 6 _ 3 ⟨i,h,fun j hj => blueUnique j i hj h⟩)
  · exact Or.inl old

theorem compatibility {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d) (s : System e)
    (u : Fin 9) (fresh : Fresh e u) (ch : Chart)
    (n : ch.frame.old+1=6) (code : ch.frame.word=root) :
    blueCompatible ch (radial e u)=true := by
  apply List.all_eq_true.mpr
  intro i im
  have hi : i<6 := by simpa only [n] using List.mem_range.mp im
  let a : Fin 6 := ⟨i,hi⟩
  by_cases blue : digit5 (radial e u) i=3
  · apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro j jm
    have hj : j<6 := by simpa only [n] using List.mem_range.mp jm
    let b : Fin 6 := ⟨j,hj⟩
    by_cases eq : i=j
    · simp [eq]
    · apply Bool.or_eq_true_iff.mpr
      right
      have ne : a≠b := fun h => eq (congrArg Fin.val h)
      have eb : col e (e.site a) u=3 := (red_digit e u a).symm.trans blue
      have no : label (board 6 root) a b≠3 := by
        intro hit
        have c : col e (e.site a) (e.site b)=3 := by
          apply e.colour.injective
          exact ((inverseHue e).symm_apply_apply _).trans ((e.edges a b ne).trans (congrArg e.colour hit))
        have same := s.same 3 (Or.inl rfl) (e.site a) u (e.site b) (fresh a) (e.site.injective.ne ne) eb c
        exact fresh b same.symm
      have value : distanceEdge ch i j=(label (board 6 root) a b).val := by
        by_cases small : i≤j
        · have ab : a≤b := small
          simp [distanceEdge,n,code,label,board,min_eq_left small,max_eq_right small,min_eq_left ab,max_eq_right ab,a,b]
        · have ab : b≤a := by change j≤i; omega
          have ji : j≤i := by omega
          simp [distanceEdge,n,code,label,board,min_eq_right ji,max_eq_left ji,min_eq_right ab,max_eq_left ab,a,b]
      have diff : distanceEdge ch i j≠3 := fun h => no (Fin.ext (value.symm.trans h))
      simpa using diff
  · have diff : (digit5 (radial e u) i).val≠3 := fun h => blue (Fin.ext h)
    simp [diff]

theorem group_mask {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d) (s : System e)
    (u : Fin 9) (fresh : Fresh e u) (g : Selection) (stage : g.kind=2) (size : g.arity=6) :
    guard g (mask 6 (radial e u))=true := by
  have hit := (row _ e s u fresh).1
  simpa [guard,stage,size,weight] using hit

theorem group_pass {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d) (s : System e)
    (u : Fin 9) (fresh : Fresh e u) (t : Trial) (stage : t.kind=2)
    (size : t.chart.frame.old+1=6) (code : t.chart.frame.word=root) (old : t.old=oldCounts 6 root)
    (bound : (joined t.old (radialProfile 6 (radial e u))).a≤10 ∧
      (joined t.old (radialProfile 6 (radial e u))).b≤10 ∧
      (joined t.old (radialProfile 6 (radial e u))).c≤10) :
    qualifies t (radial e u) 0=true := by
  obtain ⟨red,blue,alt⟩ := row root e s u fresh
  have compatible := compatibility e s u fresh t.chart size code
  simp only [qualifies,stage,size,if_neg (by decide : ¬2=0),if_neg (by decide : ¬2=1),
    compatible,Bool.and_true,decide_eq_true_eq]
  exact ⟨red,blue,old.symm ▸ alt,bound⟩

theorem different_words {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d) (s : System e)
    (u v : Fin 9) (hu : Fresh e u) (hv : Fresh e v) (ne : u≠v) : radial e u≠radial e v := by
  intro eq
  obtain ⟨a,hit,_⟩ := s.red u hu
  have same : col e (e.site a) v=4 := by
    rw [←red_digit,←eq,red_digit]
    exact hit
  exact ne (s.same 4 (Or.inr rfl) (e.site a) u v (hu a) (hv a) hit same)

private theorem positions_disjoint {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d)
    (s : System e) (u v : Fin 9) (fu : Fresh e u) (fv : Fresh e v) (ne : u≠v)
    (c : Fin 5) (special : c=3 ∨ c=4) :
    position (radial e u) c.val=6 ∨ position (radial e u) c.val≠position (radial e v) c.val := by
  rcases position_cases (radial e u) c with ⟨none,_⟩|⟨i,ip,ic⟩
  · exact Or.inl none
  · right
    intro eq
    rcases position_cases (radial e v) c with ⟨none,_⟩|⟨j,jp,jc⟩
    · have a := ip.symm.trans (eq.trans none)
      omega
    · have h : i=j := Fin.ext (ip.symm.trans (eq.trans jp))
      subst j
      exact ne (s.same c special (e.site i) u v (fu i) (fv i) ((red_digit _ _ _).symm.trans ic) ((red_digit _ _ _).symm.trans jc))

theorem separated_sites {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d) (s : System e)
    (u v w : Fin 9) (fu : Fresh e u) (fv : Fresh e v) (fw : Fresh e w)
    (a : radial e u<radial e v) (b : radial e v<radial e w) :
    separated (findRow (radial e u)) (findRow (radial e v)) (findRow (radial e w))=true := by
  have uv : u≠v := fun h => a.ne (congrArg (radial e) h)
  have uw : u≠w := fun h => (a.trans b).ne (congrArg (radial e) h)
  have vw : v≠w := fun h => b.ne (congrArg (radial e) h)
  have nonzero (x : Fin 9) (fx : Fresh e x) : position (radial e x) 4≠6 := by
    obtain ⟨i,hit,only⟩ := s.red x fx
    have loc := position_of_present (radial e x) 4 i ((red_digit _ _ _).trans hit)
      (fun j eq => only j ((red_digit _ _ _).symm.trans eq))
    omega
  apply decide_eq_true
  exact ⟨a,b,(positions_disjoint e s u v fu fv uv 4 (Or.inr rfl)).resolve_left (nonzero u fu),
    (positions_disjoint e s u w fu fw uw 4 (Or.inr rfl)).resolve_left (nonzero u fu),
    (positions_disjoint e s v w fv fw vw 4 (Or.inr rfl)).resolve_left (nonzero v fv),
    positions_disjoint e s u v fu fv uv 3 (Or.inl rfl),
    positions_disjoint e s u w fu fw uw 3 (Or.inl rfl),
    positions_disjoint e s v w fv fw vw 3 (Or.inl rfl)⟩

end Erdos132.NineMatchingNumerics
#print axioms Erdos132.NineMatchingNumerics.group_mask
#print axioms Erdos132.NineMatchingNumerics.group_pass
#print axioms Erdos132.NineMatchingNumerics.different_words
#print axioms Erdos132.NineMatchingNumerics.separated_sites
