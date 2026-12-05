"""Inline the verified 1,899-region trie seed into the original 8,779-row monolithic candidate."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent


def source_body(raw):
    return '\n'.join(x for x in raw.splitlines() if not x.startswith(('import ','#print axioms '))).strip()+'\n'


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('candidate',type=Path)
    p.add_argument('seeds',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    s=a.candidate.read_text()
    cut=s.index('def closed := checkRegions members (List.range waveMasks.size)')
    head=s[:cut]+'end W40Joint\n\n'+source_body((HERE/'SeedChunks.lean').read_text())
    with ZipFile(a.seeds) as z:
        for i in range(15):
            for prefix in ['GlobalSeed','GlobalPrefix']:
                head+='\n'+source_body(z.read(f'{prefix}{i}.lean').decode())
    head+='\n'+source_body((HERE/'GlobalInitial.lean').read_text())+'\nnamespace W40Joint\n'
    head+='open W40PackedBoard W40SharedWorlds W40SharedGeometry W40Coloring W40Reflection W40PairData W40FullPairs\n'
    tail=s[cut:]
    tail=tail.replace('def closed := checkRegions members (List.range waveMasks.size)','''def cachedCheck (n : Nat) (b : Board) (ws : List Nat) : Bool :=
  let m := (1 <<< n)-1
  (conflicts (applyWaves m b ws) 1040 &&& m) == m

def closed := cachedCheck 17329 W40TrieGlobalInitial.normalized.val (List.range waveMasks.size)

theorem checked_cache_eq (rs : List Region) (n : Nat) (width : W40SharedWorlds.size rs = n)
    (cache : {b : Board // W40SharedWorlds.populate rs 0 ⟨W40SharedWorlds.size rs,.empty⟩ = b}) (ws : List Nat) :
    cachedCheck n cache.val ws = checkRegions rs ws := by
  unfold cachedCheck checkRegions
  rw [← cache.property, ← width, Nat.one_shiftLeft]

set_option maxRecDepth 16384 in
theorem closed_eq : closed = checkRegions members (List.range waveMasks.size) :=
  checked_cache_eq members 17329 W40TrieGlobalInitial.width W40TrieGlobalInitial.normalized (List.range waveMasks.size)
''',1)
    old='exact bindRegion members _ verified.1 verified.2 (treeAt i) mem hp hq'
    assert tail.count(old)==1
    tail=tail.replace(old,'exact bindRegion members _ verified.1 (closed_eq ▸ verified.2) (treeAt i) mem hp hq',1)
    out=head+tail;a.out.write_text(out)
    print(json.dumps({'source_bytes':len(out.encode()),'source_sha256':sha256(out.encode()).hexdigest(),'input_candidate_sha256':sha256(s.encode()).hexdigest()}))


if __name__=='__main__':main()
