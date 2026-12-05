"""Render exact dyadic rank checks for the marks in a witness packet."""


def render_endpoints(packet):
    marks = packet["marks"]
    horizon = packet["horizon"]
    numerator = packet.get("coefficient_numerator", packet.get("coefficient"))
    denominator = packet.get("coefficient_denominator", 1)
    if not isinstance(numerator, int) or numerator <= 0 or denominator <= 0:
        raise ValueError("expected a positive rational coefficient")
    if not isinstance(horizon, int) or horizon < 0 or len(marks) != (1 << horizon) + 1:
        raise ValueError("witness length does not match the horizon")
    caps = [numerator * (k + 1) * 4**k // denominator for k in range(horizon + 1)]
    if any(marks[1 << k] > limit for k, limit in enumerate(caps)):
        raise ValueError("a dyadic mark exceeds its exact cap")
    size = len(marks)
    limit = caps[-1] + 1
    cap = f"{numerator} * (k + 1) * (2 ^ k) ^ 2"
    if denominator != 1:
        cap += f" / {denominator}"
    statement = f"W69Compact.Prefix (fun k => 2 ^ k) (fun k => {cap}) {horizon}"
    return statement, f"""private def rankArray : Array ℕ := marks.toArray

private theorem marks_eq : rankArray.toList = marks := by simp [rankArray]

private theorem marks_size : rankArray.size = {size} := by decide +kernel

private def atRank (i : Fin {size}) : ℕ :=
  rankArray[i.val]'(by rw [marks_size]; exact i.isLt)

private theorem atRank_mem (i : Fin {size}) : atRank i ∈ marks := by
  rw [← marks_eq]
  have h : i.val < rankArray.size := by rw [marks_size]; exact i.isLt
  exact Array.getElem_mem_toList (xs := rankArray) h

private theorem strictlyIncreasing : StrictMono atRank :=
  Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

private theorem pointsBounded : ∀ i : Fin {size}, atRank i < {limit} := by decide +kernel

private theorem rankBounds : ∀ k : Fin {horizon + 1},
    rankArray[2 ^ k.val]! ≤ (fun k : ℕ => {cap}) k.val := by
  decide +kernel

theorem prefix_of_sidon (sidon : IsSidon {{x : ℕ | x ∈ marks}}) :
    {statement} := by
  let p : Fin {size} → Fin {limit} := fun i => ⟨atRank i, pointsBounded i⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i j hij
    exact strictlyIncreasing hij
  · intro i j u v he
    exact sidon _ (atRank_mem i) _ (atRank_mem j) _ (atRank_mem u) _ (atRank_mem v) he
  · intro k i hi
    change atRank i ≤ (fun k : ℕ => {cap}) k.val
    have hv : i.val < rankArray.size := by rw [marks_size]; exact i.isLt
    change i.val = 2 ^ k.val at hi
    calc
      atRank i = rankArray[i.val]! := (getElem!_pos rankArray i.val hv).symm
      _ = rankArray[2 ^ k.val]! := congrArg (fun n : ℕ => rankArray[n]!) hi
      _ ≤ _ := rankBounds k"""
