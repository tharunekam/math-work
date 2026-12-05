"""Substitute a path-copying bit column trie into the shared-world evaluator and its existing proof interface."""
from pathlib import Path
import hashlib,json,argparse
p=argparse.ArgumentParser(description=__doc__)
for n in ['source','trie','out']:p.add_argument(n,type=Path)
a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True)
src=a.source.read_text();trie='\n'.join(l for l in a.trie.read_text().splitlines() if not l.startswith(('import ','#print axioms ')))+'\n'
start=src.index('namespace W40PackedBoard\n');end=src.index('def modelsClause',start)
s=src[:start]+trie+'''
namespace W40PackedBoard
abbrev Lit := Nat × Bool
structure Board where
  width : Nat
  bits : W40MaskTrie.Trie

abbrev key := W40MaskTrie.key
def neg (l : Lit) : Lit := (l.1,!l.2)
def col (b : Board) (l : Lit) := W40MaskTrie.get b.bits (key l)
def put (b : Board) (l : Lit) (rows : Nat) : Board :=
  if rows=0 then b else
  if rows &&& col b l = rows then b else
    ⟨b.width,W40MaskTrie.add b.bits (key l) rows⟩

def Good (v : Nat → Bool) (world : Nat) (b : Board) : Prop := W40MaskTrie.Good v world b.bits

theorem put_good {v : Nat → Bool} {row rows : Nat} {a : Board} {l : Lit}
    (hg : Good v row a) (ok : rows.testBit row = true → v l.1 = l.2) :
    Good v row (put a l rows) := by
  unfold put
  split
  next => exact hg
  next =>
    split
    next => exact hg
    next => exact W40MaskTrie.add_good hg ok

'''+src[end:]
s=s.replace('⟨t.count,0⟩','⟨t.count,.empty⟩').replace('⟨width,0⟩','⟨width,.empty⟩').replace('⟨size cs,0⟩','⟨size cs,.empty⟩')
before=s.index('  · intro k hk',s.index('theorem seed_good'));after=s.index('  · exact Or.inr',before)
s=s[:before]+'  · exact W40MaskTrie.empty_good _ _\n'+s[after:]
before=s.index(' := by\n    intro l bit',s.index('have empty : Good v r'));after=s.index('  have good :',before)
s=s[:before]+' := W40MaskTrie.empty_good _ _\n'+s[after:]
common=s[:s.index('namespace W40FullCover\n')];common='import Init\n'+common.split('\n',1)[1]
(a.out/'Common.lean').write_text(common);(a.out/'Full.lean').write_text(s)
(a.out/'source.json').write_text(json.dumps({'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'source_bytes':len(s.encode()),'base_sha256':hashlib.sha256(src.encode()).hexdigest(),'trie_sha256':hashlib.sha256(a.trie.read_bytes()).hexdigest()},indent=2)+'\n')
