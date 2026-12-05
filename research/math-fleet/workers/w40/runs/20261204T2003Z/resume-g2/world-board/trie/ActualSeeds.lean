import MaskTrie
namespace W40ActualTrieSeeds
open W40MaskTrie
def bits (start width : Nat) := (2^width-1) <<< start
def plant (t : Trie) (start width : Nat) (keys : List Nat) :=
  keys.foldl (fun tree k => add tree k (bits start width)) t
def board0 := plant .empty 0 1 [1118, 1080, 1012, 590, 548, 0, 211, 1113]
def board1 := plant board0 1 1 [1080, 1012, 704, 210, 0, 571, 1113]
def board2 := plant board1 2 1 [1080, 1012, 590, 548, 0, 211, 1113, 1119]
def board3 := plant board2 17326 1 [1112, 1106, 1052, 956, 718, 570, 212, 210, 1, 3, 393, 591, 705, 913, 1013, 1101, 1117, 1119]
def board4 := plant board3 17327 1 [1116, 1112, 1106, 1052, 956, 718, 570, 212, 210, 1, 3, 393, 591, 705, 913, 1013, 1101, 1119]
def board5 := plant board4 17328 1 [1116, 1112, 1106, 1052, 956, 718, 570, 212, 210, 2, 1, 393, 591, 705, 913, 1013, 1101, 1119]
def correct := (get board5 0 == (bits 0 1 ||| bits 1 1 ||| bits 2 1)) &&
  (get board5 1 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 2 == (bits 17328 1)) &&
  (get board5 3 == (bits 17326 1 ||| bits 17327 1)) &&
  (get board5 210 == (bits 1 1 ||| bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 211 == (bits 0 1 ||| bits 2 1)) &&
  (get board5 212 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 393 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 548 == (bits 0 1 ||| bits 2 1)) &&
  (get board5 570 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 571 == (bits 1 1)) &&
  (get board5 590 == (bits 0 1 ||| bits 2 1)) &&
  (get board5 591 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 704 == (bits 1 1)) &&
  (get board5 705 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 718 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 913 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 956 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 1012 == (bits 0 1 ||| bits 1 1 ||| bits 2 1)) &&
  (get board5 1013 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 1052 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 1080 == (bits 0 1 ||| bits 1 1 ||| bits 2 1)) &&
  (get board5 1101 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 1106 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 1112 == (bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 1113 == (bits 0 1 ||| bits 1 1 ||| bits 2 1)) &&
  (get board5 1116 == (bits 17327 1 ||| bits 17328 1)) &&
  (get board5 1117 == (bits 17326 1)) &&
  (get board5 1118 == (bits 0 1)) &&
  (get board5 1119 == (bits 2 1 ||| bits 17326 1 ||| bits 17327 1 ||| bits 17328 1)) &&
  (get board5 2079 == (0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem actual_seed_columns : correct = true := by decide +kernel
end W40ActualTrieSeeds
#print axioms W40ActualTrieSeeds.actual_seed_columns
