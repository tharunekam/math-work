import AllSquareTriples
import TripleFullRoot3200003
import TripleFullRoot3200027
import TripleFullRoot3200033
import TripleFullRoot3200039
import TripleFullRoot3200051
import TripleFullRoot3200069
import TripleFullRoot3200081

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem complete {m : ℕ} (lo : 3200001 ≤ m) (hi : m ≤ 3200100) (prime : Nat.Prime m) : AllOriginal m := by
  have exclude3200001 : m ≠ 3200001 := by
    intro hm
    have bad : ¬Nat.Prime 3200001 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200002 : m ≠ 3200002 := by
    intro hm
    have bad : ¬Nat.Prime 3200002 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  by_cases same : m = 3200003
  · simpa only [same] using all3200003
  have exclude3200004 : m ≠ 3200004 := by
    intro hm
    have bad : ¬Nat.Prime 3200004 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200005 : m ≠ 3200005 := by
    intro hm
    have bad : ¬Nat.Prime 3200005 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 5 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200006 : m ≠ 3200006 := by
    intro hm
    have bad : ¬Nat.Prime 3200006 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200007 : m ≠ 3200007 := by
    intro hm
    have bad : ¬Nat.Prime 3200007 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200008 : m ≠ 3200008 := by
    intro hm
    have bad : ¬Nat.Prime 3200008 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200009 : m ≠ 3200009 := by
    intro hm
    have bad : ¬Nat.Prime 3200009 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 41 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200010 : m ≠ 3200010 := by
    intro hm
    have bad : ¬Nat.Prime 3200010 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200011 : m ≠ 3200011 := by
    intro hm
    have bad : ¬Nat.Prime 3200011 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 751 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200012 : m ≠ 3200012 := by
    intro hm
    have bad : ¬Nat.Prime 3200012 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200013 : m ≠ 3200013 := by
    intro hm
    have bad : ¬Nat.Prime 3200013 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200014 : m ≠ 3200014 := by
    intro hm
    have bad : ¬Nat.Prime 3200014 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200015 : m ≠ 3200015 := by
    intro hm
    have bad : ¬Nat.Prime 3200015 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 5 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200016 : m ≠ 3200016 := by
    intro hm
    have bad : ¬Nat.Prime 3200016 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200017 : m ≠ 3200017 := by
    intro hm
    have bad : ¬Nat.Prime 3200017 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 43 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200018 : m ≠ 3200018 := by
    intro hm
    have bad : ¬Nat.Prime 3200018 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200019 : m ≠ 3200019 := by
    intro hm
    have bad : ¬Nat.Prime 3200019 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200020 : m ≠ 3200020 := by
    intro hm
    have bad : ¬Nat.Prime 3200020 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200021 : m ≠ 3200021 := by
    intro hm
    have bad : ¬Nat.Prime 3200021 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 11 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200022 : m ≠ 3200022 := by
    intro hm
    have bad : ¬Nat.Prime 3200022 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200023 : m ≠ 3200023 := by
    intro hm
    have bad : ¬Nat.Prime 3200023 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 449 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200024 : m ≠ 3200024 := by
    intro hm
    have bad : ¬Nat.Prime 3200024 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200025 : m ≠ 3200025 := by
    intro hm
    have bad : ¬Nat.Prime 3200025 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200026 : m ≠ 3200026 := by
    intro hm
    have bad : ¬Nat.Prime 3200026 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  by_cases same : m = 3200027
  · simpa only [same] using all3200027
  have exclude3200028 : m ≠ 3200028 := by
    intro hm
    have bad : ¬Nat.Prime 3200028 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200029 : m ≠ 3200029 := by
    intro hm
    have bad : ¬Nat.Prime 3200029 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 7 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200030 : m ≠ 3200030 := by
    intro hm
    have bad : ¬Nat.Prime 3200030 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200031 : m ≠ 3200031 := by
    intro hm
    have bad : ¬Nat.Prime 3200031 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200032 : m ≠ 3200032 := by
    intro hm
    have bad : ¬Nat.Prime 3200032 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  by_cases same : m = 3200033
  · simpa only [same] using all3200033
  have exclude3200034 : m ≠ 3200034 := by
    intro hm
    have bad : ¬Nat.Prime 3200034 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200035 : m ≠ 3200035 := by
    intro hm
    have bad : ¬Nat.Prime 3200035 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 5 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200036 : m ≠ 3200036 := by
    intro hm
    have bad : ¬Nat.Prime 3200036 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200037 : m ≠ 3200037 := by
    intro hm
    have bad : ¬Nat.Prime 3200037 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200038 : m ≠ 3200038 := by
    intro hm
    have bad : ¬Nat.Prime 3200038 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  by_cases same : m = 3200039
  · simpa only [same] using all3200039
  have exclude3200040 : m ≠ 3200040 := by
    intro hm
    have bad : ¬Nat.Prime 3200040 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200041 : m ≠ 3200041 := by
    intro hm
    have bad : ¬Nat.Prime 3200041 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 13 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200042 : m ≠ 3200042 := by
    intro hm
    have bad : ¬Nat.Prime 3200042 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200043 : m ≠ 3200043 := by
    intro hm
    have bad : ¬Nat.Prime 3200043 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200044 : m ≠ 3200044 := by
    intro hm
    have bad : ¬Nat.Prime 3200044 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200045 : m ≠ 3200045 := by
    intro hm
    have bad : ¬Nat.Prime 3200045 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 5 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200046 : m ≠ 3200046 := by
    intro hm
    have bad : ¬Nat.Prime 3200046 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200047 : m ≠ 3200047 := by
    intro hm
    have bad : ¬Nat.Prime 3200047 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 113 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200048 : m ≠ 3200048 := by
    intro hm
    have bad : ¬Nat.Prime 3200048 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200049 : m ≠ 3200049 := by
    intro hm
    have bad : ¬Nat.Prime 3200049 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200050 : m ≠ 3200050 := by
    intro hm
    have bad : ¬Nat.Prime 3200050 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  by_cases same : m = 3200051
  · simpa only [same] using all3200051
  have exclude3200052 : m ≠ 3200052 := by
    intro hm
    have bad : ¬Nat.Prime 3200052 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200053 : m ≠ 3200053 := by
    intro hm
    have bad : ¬Nat.Prime 3200053 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 79 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200054 : m ≠ 3200054 := by
    intro hm
    have bad : ¬Nat.Prime 3200054 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200055 : m ≠ 3200055 := by
    intro hm
    have bad : ¬Nat.Prime 3200055 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200056 : m ≠ 3200056 := by
    intro hm
    have bad : ¬Nat.Prime 3200056 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200057 : m ≠ 3200057 := by
    intro hm
    have bad : ¬Nat.Prime 3200057 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 7 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200058 : m ≠ 3200058 := by
    intro hm
    have bad : ¬Nat.Prime 3200058 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200059 : m ≠ 3200059 := by
    intro hm
    have bad : ¬Nat.Prime 3200059 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 23 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200060 : m ≠ 3200060 := by
    intro hm
    have bad : ¬Nat.Prime 3200060 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200061 : m ≠ 3200061 := by
    intro hm
    have bad : ¬Nat.Prime 3200061 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200062 : m ≠ 3200062 := by
    intro hm
    have bad : ¬Nat.Prime 3200062 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200063 : m ≠ 3200063 := by
    intro hm
    have bad : ¬Nat.Prime 3200063 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 17 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200064 : m ≠ 3200064 := by
    intro hm
    have bad : ¬Nat.Prime 3200064 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200065 : m ≠ 3200065 := by
    intro hm
    have bad : ¬Nat.Prime 3200065 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 5 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200066 : m ≠ 3200066 := by
    intro hm
    have bad : ¬Nat.Prime 3200066 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200067 : m ≠ 3200067 := by
    intro hm
    have bad : ¬Nat.Prime 3200067 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200068 : m ≠ 3200068 := by
    intro hm
    have bad : ¬Nat.Prime 3200068 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  by_cases same : m = 3200069
  · simpa only [same] using all3200069
  have exclude3200070 : m ≠ 3200070 := by
    intro hm
    have bad : ¬Nat.Prime 3200070 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200071 : m ≠ 3200071 := by
    intro hm
    have bad : ¬Nat.Prime 3200071 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 7 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200072 : m ≠ 3200072 := by
    intro hm
    have bad : ¬Nat.Prime 3200072 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200073 : m ≠ 3200073 := by
    intro hm
    have bad : ¬Nat.Prime 3200073 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200074 : m ≠ 3200074 := by
    intro hm
    have bad : ¬Nat.Prime 3200074 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200075 : m ≠ 3200075 := by
    intro hm
    have bad : ¬Nat.Prime 3200075 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 5 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200076 : m ≠ 3200076 := by
    intro hm
    have bad : ¬Nat.Prime 3200076 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200077 : m ≠ 3200077 := by
    intro hm
    have bad : ¬Nat.Prime 3200077 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 487 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200078 : m ≠ 3200078 := by
    intro hm
    have bad : ¬Nat.Prime 3200078 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200079 : m ≠ 3200079 := by
    intro hm
    have bad : ¬Nat.Prime 3200079 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200080 : m ≠ 3200080 := by
    intro hm
    have bad : ¬Nat.Prime 3200080 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  by_cases same : m = 3200081
  · simpa only [same] using all3200081
  have exclude3200082 : m ≠ 3200082 := by
    intro hm
    have bad : ¬Nat.Prime 3200082 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200083 : m ≠ 3200083 := by
    intro hm
    have bad : ¬Nat.Prime 3200083 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 509 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200084 : m ≠ 3200084 := by
    intro hm
    have bad : ¬Nat.Prime 3200084 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200085 : m ≠ 3200085 := by
    intro hm
    have bad : ¬Nat.Prime 3200085 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200086 : m ≠ 3200086 := by
    intro hm
    have bad : ¬Nat.Prime 3200086 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200087 : m ≠ 3200087 := by
    intro hm
    have bad : ¬Nat.Prime 3200087 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 11 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200088 : m ≠ 3200088 := by
    intro hm
    have bad : ¬Nat.Prime 3200088 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200089 : m ≠ 3200089 := by
    intro hm
    have bad : ¬Nat.Prime 3200089 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 47 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200090 : m ≠ 3200090 := by
    intro hm
    have bad : ¬Nat.Prime 3200090 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200091 : m ≠ 3200091 := by
    intro hm
    have bad : ¬Nat.Prime 3200091 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200092 : m ≠ 3200092 := by
    intro hm
    have bad : ¬Nat.Prime 3200092 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200093 : m ≠ 3200093 := by
    intro hm
    have bad : ¬Nat.Prime 3200093 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 13 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200094 : m ≠ 3200094 := by
    intro hm
    have bad : ¬Nat.Prime 3200094 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200095 : m ≠ 3200095 := by
    intro hm
    have bad : ¬Nat.Prime 3200095 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 5 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200096 : m ≠ 3200096 := by
    intro hm
    have bad : ¬Nat.Prime 3200096 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200097 : m ≠ 3200097 := by
    intro hm
    have bad : ¬Nat.Prime 3200097 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200098 : m ≠ 3200098 := by
    intro hm
    have bad : ¬Nat.Prime 3200098 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200099 : m ≠ 3200099 := by
    intro hm
    have bad : ¬Nat.Prime 3200099 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 7 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  have exclude3200100 : m ≠ 3200100 := by
    intro hm
    have bad : ¬Nat.Prime 3200100 := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 2 (by decide +kernel) with one | all <;> omega
    exact bad (hm ▸ prime)
  omega

#print axioms complete

end A154258.AllSquareTriples.TripleFull
