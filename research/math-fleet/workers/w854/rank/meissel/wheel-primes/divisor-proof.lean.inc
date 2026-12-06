private def shortDivisors : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839]

private theorem shortSpec {p : Nat} : p ∈ shortDivisors ↔ p < 846 ∧ Nat.Prime p := by
  have table : shortDivisors = (List.range 846).filter (fun q : Nat => decide q.Prime) := by decide +kernel
  rw [table, List.mem_filter, List.mem_range, decide_eq_true_eq]

private def divisorsFor (limit : Nat) : List Nat :=
  if limit ≤ 715716 then shortDivisors else List.range' 2 3199

private theorem divisorsFor_two {p limit : Nat} (h : p ∈ divisorsFor limit) : 2 ≤ p := by
  unfold divisorsFor at h
  split_ifs at h
  · exact (shortSpec.mp h).2.two_le
  · exact (List.mem_range'_1.mp h).1

private theorem prime_mem_divisorsFor {p limit : Nat} (hp : Nat.Prime p) (hb : p < 3201)
    (hs : p ^ 2 < limit) : p ∈ divisorsFor limit := by
  unfold divisorsFor
  split_ifs with h
  · refine shortSpec.mpr ⟨?_, hp⟩
    by_contra! large
    have hh := Nat.pow_le_pow_left large 2
    norm_num at hh
    omega
  · exact List.mem_range'_1.mpr ⟨hp.two_le, by omega⟩

