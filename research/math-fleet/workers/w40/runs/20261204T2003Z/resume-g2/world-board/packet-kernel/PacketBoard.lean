import PhysicalFast

namespace W40PacketBoard
open W40PackedBoard
abbrev Trie := W40MaskTrie.Trie

def room : Nat := 17329
def activeMask : Nat := (1 <<< room)-1

def physicalColumn (low : Nat) (power : Nat) (t : Trie) (k : Nat) : Nat :=
  (W40MaskTrie.get t (k >>> power) >>> (room * (k &&& low))) &&& activeMask

def incoming (low power : Nat) (t : Trie) (l : Lit) (bits : Nat) : Trie :=
  if bits = 0 then t else
    let k := key l
    let block := k >>> power
    let shifted := bits <<< (room * (k &&& low))
    match W40TrieUpdate.updateAux shifted (block+1) t block with
    | none => t
    | some next => next

def block (power : Nat) (old : Board) (index : Nat) : Nat :=
  let width := 1 <<< power
  (List.range width).foldl (fun total i =>
    total ||| (W40MaskTrie.get old.bits (index*width+i) <<< (room*i))) 0

def pack (power : Nat) (old : Board) : Trie :=
  let width := 1 <<< power
  (List.range ((2080+width-1)/width)).foldl (fun tree i =>
    W40MaskTrie.set tree i (block power old i)) .empty

def row (power low : Nat) (t : Trie) (c : List Lit) : Trie :=
  let col := fun l => physicalColumn low power t (key (neg l))
  let put := incoming low power
  match c with
  | [x] => put t x activeMask
  | [x,y] => put (put t x (col y)) y (col x)
  | [x,y,z] =>
    let f := col x
    let g := col y
    let h := col z
    put (put (put t x (g &&& h)) y (f &&& h)) z (f &&& g)
  | [x,y,z,w] =>
    let f := col x
    let g := col y
    let h := col z
    let k := col w
    let fg := f &&& g
    let hk := h &&& k
    put (put (put (put t x (g &&& hk)) y (f &&& hk)) z (fg &&& k)) w (fg &&& h)
  | _ => t

def sweep (power : Nat) (rs : List (List Lit)) (t : Trie) : Trie :=
  rs.foldl (row power ((1 <<< power)-1)) t

def agrees (power : Nat) (packed : Trie) (ordinary : Board) : Bool :=
  (List.range 2080).all fun k =>
    physicalColumn ((1 <<< power)-1) power packed k == W40MaskTrie.get ordinary.bits k

end W40PacketBoard
