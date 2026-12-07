import ElevenWordExtension

namespace Erdos132.ElevenTemplateBudget

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def twos : Counts := ⟨2,2,2,2,2⟩

def insertColour (p : Counts) (k : Nat) : Counts :=
  ⟨p.a+(if k=0 then 1 else 0),p.b+(if k=1 then 1 else 0),
   p.c+(if k=2 then 1 else 0),p.d+(if k=3 then 1 else 0),
   p.e+(if k=4 then 1 else 0)⟩

private def cappedStep (m : Model) (q : Counts) : Bool :=
  decide (13 < (extremes (add m.base q)).2) || !necessary m q ||
    decide (m = model139 ∧ q = twos)

private def cappedModel (m : Model) : Bool :=
  decide (13 < (extremes m.base).2) || (increments 10).all (cappedStep m)

private theorem grade6 : cappedModel model6 = true := by decide +kernel
private theorem grade62 : cappedModel model62 = true := by decide +kernel
private theorem grade63 : cappedModel model63 = true := by decide +kernel
private theorem grade139 : cappedModel model139 = true := by decide +kernel

private theorem allCapped : models.all cappedModel = true := by
  simp only [models,List.all_cons,List.all_nil,grade6,grade62,grade63,grade139]
  decide +kernel

private theorem base_le (m : Model) (q : Counts) : (extremes m.base).2 ≤ (extremes (add m.base q)).2 := by
  simp only [extremes,add]
  omega

private theorem recognized (m : Model) (hm : m∈models) (q : Counts) (sum : total q = 10)
    (cap : (extremes (add m.base q)).2 ≤ 13) (compatible : necessary m q = true) :
    m=model139 ∧ q=twos := by
  have low : (extremes m.base).2 ≤ 13 := Nat.le_trans (base_le m q) cap
  have checked := List.all_eq_true.mp allCapped m hm
  have ok : (increments 10).all (cappedStep m) = true := by
    simpa [cappedModel,Nat.not_lt_of_ge low] using checked
  have h := List.all_eq_true.mp ok q (mem_increments q sum)
  simpa [cappedStep,Nat.not_lt_of_ge cap,compatible] using h

private theorem localRows : model139.rows.all (fun r => colors.all (fun k =>
    !allowed.contains (extremes (deleted (add model139.base twos) r k)) ||
      decide (insertColour r k=twos))) = true := by decide +kernel

/-- If one deletion is a listed ten-site template, the other ten deletions
have listed extreme frequencies, and every full count is at most thirteen,
every vertex has exactly two edges of each hue. -/
theorem capped_assignment (m : Model) (hm : m ∈ models) (xs : Assignment)
    (ten : xs.length=10) (rows : m.rows=xs.map Prod.fst)
    (valid : ∀ p ∈ xs, p.2 ∈ colors)
    (cards : ∀ p ∈ xs, extremes (deleted (add m.base (assigned xs)) p.1 p.2) ∈ allowed)
    (cap : (extremes (add m.base (assigned xs))).2 ≤ 13) :
    m=model139 ∧ assigned xs=twos ∧ ∀ p ∈ xs, insertColour p.1 p.2=twos := by
  have ok := assignment_necessary m (assigned xs) xs rows valid (entry_assigned xs) cards
  obtain ⟨rfl,added⟩ := recognized m hm _ ((total_assigned xs valid).trans ten) cap ok
  refine ⟨rfl,added,?_⟩
  intro p hp
  have row : p.1 ∈ model139.rows := rows ▸ List.mem_map.mpr ⟨p,hp,rfl⟩
  have color := List.all_eq_true.mp (List.all_eq_true.mp localRows p.1 row) p.2 (valid p hp)
  have card := cards p hp
  rw [added] at card
  simpa [card] using color

theorem capped_word (w incoming : List Nat) (hw : w ∈ words) (ten : incoming.length=10)
    (valid : ∀ k ∈ incoming, k ∈ colors)
    (cards : ∀ p ∈ withStar w incoming, ∃ c ∈ models,
      extremes (deleted (histogram (w++incoming)) p.1 p.2)=extremes c.base)
    (cap : (extremes (histogram (w++incoming))).2≤13) :
    fromWord w=model139 ∧ histogram incoming=twos ∧
      ∀ p ∈ withStar w incoming, insertColour p.1 p.2=twos := by
  let m := fromWord w
  let xs := withStar w incoming
  have nr : m.rows.length=10 := by simp [m,fromWord]
  have fst : xs.map Prod.fst=m.rows := List.map_fst_zip (l₁:=m.rows) (l₂:=incoming) (by omega)
  have snd : xs.map Prod.snd=incoming := List.map_snd_zip (l₁:=m.rows) (l₂:=incoming) (by omega)
  have len := (congrArg List.length snd).trans ten
  simp only [List.length_map] at len
  have full : histogram (w++incoming)=add m.base (assigned xs) := by
    rw [histogram_append,assigned_eq,snd]; rfl
  have ans := capped_assignment m (listed hw) xs len fst.symm
    (fun p hp => valid p.2 (snd ▸ List.mem_map.mpr ⟨p,hp,rfl⟩))
    (by
      intro p hp
      obtain ⟨c,hc,eq⟩ := cards p hp
      rw [←full,eq]
      exact allowed_model _ hc)
    (full ▸ cap)
  exact ⟨ans.1,by simpa [assigned_eq,snd] using ans.2.1,ans.2.2⟩

end Erdos132.ElevenTemplateBudget

#print axioms Erdos132.ElevenTemplateBudget.capped_assignment
#print axioms Erdos132.ElevenTemplateBudget.capped_word
