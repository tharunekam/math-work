import RankFiveDirectProofJoined
import RankFiveDirectBindingCore

noncomputable section
open scoped BigOperators

namespace WastlundRankFiveDirect

open WastlundRankFiveBoxArithmetic WastlundRankFiveBoxData WastlundRankFiveBoxTransfer

theorem forward_table (x y u : ℂ) :
    5^10 * WastlundRankFiveBoxRecurrence.forwardNumerator (x+5) (y+5) ((x+5)*(y+5)*u/5) =
      WastlundRankFiveBoxRecurrence.horizon (y+5) * ((x+5)*(y+5))^5 *
        pair (lookup raw : Source) (fun i => x^i.val) (fun j => y^j.val) (fun k => u^k.val) :=
  forward_table_of_identity real_identity x y u

end WastlundRankFiveDirect
