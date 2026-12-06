"""Produce the Lean witness for every labelled 4×4 excess incidence matrix."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
PERMS = tuple(permutations(range(4)))
REPS = (4382, 4396, 4397, 4398, 4412, 4414, 4458, 4459, 4668, 4669, 4680,
        4681, 4683, 4697, 4698, 4699, 4700, 4702, 4732, 4954, 4970, 4972)

def bit(x, y):
    return 1 << (4*x+y)

def mask(edges):
    return sum(bit(x, y) for x, y in set(edges))

def permute_image(original, p, q):
    return sum(bit(p[x], q[y]) for x in range(4) for y in range(4)
               if original & bit(x, y))

def vec(items):
    return '#v[' + ','.join(map(str, items)) + ']'

def arr(items):
    return '#[' + ','.join(map(str, items)) + ']'

def make_rules():
    rules = []
    for i in range(4):
        row = 15 << (4*i)
        col = 0x1111 << i
        rules.extend([('emptyR', (i,), 0, row), ('emptyC', (i,), 0, col),
                      ('fullR', (i,), row, 0), ('fullC', (i,), col, 0)])
    found = set()
    for length in (2, 3, 4):
        for xx in permutations(range(4), length):
            for zz in permutations(range(4), length):
                edges = mask([(x, zz[j]) for j, x in enumerate(xx)] +
                             [(xx[(j+1) % length], z) for j,z in enumerate(zz)])
                if edges in found:
                    continue
                found.add(edges)
                if length == 4:
                    x, u, y, v = xx
                    args = (x, y, u, v) + zz
                else:
                    args = xx + zz
                rules.append((f'cycle{2*length}', args, edges, 0))
    return rules

def orbit_proofs(offset):
    witnesses = {}
    for i, source in enumerate(REPS):
        for pi,p in enumerate(PERMS):
            for qi,q in enumerate(PERMS):
                dst = permute_image(source, p, q)
                entry = offset + (i*24+pi)*24+qi
                if dst in witnesses:
                    assert (witnesses[dst]-offset)//576 == i
                else:
                    witnesses[dst] = entry
    return witnesses

def main():
    rules = make_rules()
    witnesses = orbit_proofs(len(rules))
    assert len(witnesses) == 6232
    table = {}
    counts = Counter()
    for m in range(65536):
        witness = next((i for i,(_, _, pos, neg) in enumerate(rules)
                        if m & pos == pos and not m & neg), None)
        if witness is None:
            witness = witnesses[m]
            counts['model'] += 1
        else:
            assert m not in witnesses
            counts[rules[witness][0]] += 1
        table[m] = witness

    out = ['import Normal35\n\n/-!\n# The 22 residual incidence masks for the 70-vertex cage problem\n\nCoordinates match the canonical edge tree. For each of the 65,536 labelled\nfour-by-four masks a small certificate gives either a forbidden configuration\nor a pair of permutations explicitly exhibiting its representative.\n-/\n\nnamespace Erdos64Cage35.TailCatalogue\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\nabbrev Block := Fin 4 → Fin 4 → Bool\n\ndef maskBlock (m : Nat) : Block := fun i j => m.testBit (4 * i.val + j.val)\n\nprivate def rowCode (r : Fin 4 → Bool) : Fin 16 :=\n  ⟨(if r 0 then 1 else 0) + (if r 1 then 2 else 0) +\n   (if r 2 then 4 else 0) + (if r 3 then 8 else 0), by split_ifs <;> decide⟩\n\nprivate def readRows (a b c d : Fin 16) : Block :=\n  fun i j => ( (![a, b, c, d] i : Fin 16).val).testBit j.val\n\nprivate theorem readCode (r : Fin 4 → Bool) (j : Fin 4) :\n    (rowCode r).val.testBit j.val = r j := by\n  have bits : ∀ (a b c d : Bool) (k : Fin 4),\n      (rowCode (![a,b,c,d] : Fin 4 → Bool)).val.testBit k.val =\n        (![a,b,c,d] : Fin 4 → Bool) k := by decide\n  calc\n    _ = (![r 0,r 1,r 2,r 3] : Fin 4 → Bool) j := bits _ _ _ _ j\n    _ = r j := by fin_cases j <;> rfl\n\nprivate theorem readRows_exact (M : Block) :\n    readRows (rowCode (M 0)) (rowCode (M 1)) (rowCode (M 2)) (rowCode (M 3)) = M := by\n  funext i j\n  fin_cases i <;> exact readCode _ j\n']
    out.append('private def images : Vector (Vector (Fin 4) 4) 24 :=\n  '+
               vec([vec(p) for p in PERMS]))
    out.append('private def image (p : Fin 24) (i : Fin 4) : Fin 4 := (images.get p).get i')
    inverses = [PERMS.index(tuple(p.index(j) for j in range(4))) for p in PERMS]
    out.append('private def invIndex (p : Fin 24) : Fin 24 := ('+
               vec(inverses)+' : Vector (Fin 24) 24).get p')
    out.append('private theorem image_inverses : ∀ (p : Fin 24) (i : Fin 4),\n  '+
               'image (invIndex p) (image p i) = i ∧ image p (image (invIndex p) i) = i := by decide')
    out.append('def representatives : Vector Nat 22 := '+vec(REPS))
    out.append('def rep (k : Fin 22) : Nat := representatives.get k')
    out.append('/-- Every row and column reordering is a concrete permutation, certified\nusing its inverse in the lexicographic list of four-symbol permutations. -/\ndef perm (k : Fin 24) : Equiv.Perm (Fin 4) where\n  toFun := image k\n  invFun := image (invIndex k)\n  left_inv := fun i => (image_inverses k i).1\n  right_inv := fun i => (image_inverses k i).2\n\n/-- A canonical representative with explicit isomorphisms of both colors. -/\ndef InCatalogue (M : Block) : Prop :=\n  ∃ p q : Equiv.Perm (Fin 4), ∃ k : Fin 22, ∀ i j, M (p i) (q j) = maskBlock (rep k) i j\n\nprivate inductive Rule\n  | emptyR (x : Fin 4)\n  | emptyC (z : Fin 4)\n  | fullR (x : Fin 4)\n  | fullC (z : Fin 4)\n  | cycle4 (x y a b : Fin 4)\n  | cycle6 (x y w a b c : Fin 4)\n  | cycle8 (x y u v a b c d : Fin 4)\n  | model (p q : Fin 24) (k : Fin 22)\n\nprivate def Matches (M : Block) : Rule → Prop\n  | .emptyR x => ∀ j, M x j = false\n  | .emptyC z => ∀ i, M i z = false\n  | .fullR x => M x 0 = true ∧ M x 1 = true ∧ M x 2 = true ∧ M x 3 = true\n  | .fullC z => M 0 z = true ∧ M 1 z = true ∧ M 2 z = true ∧ M 3 z = true\n  | .cycle4 x y a b => x ≠ y ∧ a ≠ b ∧ M x a = true ∧ M y a = true ∧\n      M x b = true ∧ M y b = true\n  | .cycle6 x y w a b c => x ≠ y ∧ x ≠ w ∧ y ≠ w ∧ a ≠ b ∧\n      M x a = true ∧ M y a = true ∧ M y b = true ∧ M w b = true ∧\n      M w c = true ∧ M x c = true\n  | .cycle8 x y u v a b c d => x ≠ y ∧ x ≠ u ∧ y ≠ u ∧ x ≠ v ∧ y ≠ v ∧ u ≠ v ∧\n      M x a = true ∧ M u a = true ∧ M u b = true ∧ M y b = true ∧\n      M y c = true ∧ M v c = true ∧ M v d = true ∧ M x d = true\n  | .model p q k => ∀ i j, M (image p i) (image q j) = maskBlock (rep k) i j\n\nprivate instance (M : Block) (r : Rule) : Decidable (Matches M r) := by\n  cases r <;> unfold Matches <;> infer_instance\n\nprivate theorem matched {M : Block} (h : TailLaws M) (r : Rule) (ok : Matches M r) :\n    InCatalogue M := by\n  cases r with\n  | emptyR x =>\n    obtain ⟨j, hj⟩ := h.rows x\n    have hf := ok j\n    rw [hj] at hf\n    contradiction\n  | emptyC z =>\n    obtain ⟨i, hi⟩ := h.cols z\n    have hf := ok i\n    rw [hi] at hf\n    contradiction\n  | fullR x => exact (h.rowMissing x ok).elim\n  | fullC z => exact (h.colMissing z ok).elim\n  | cycle4 x y a b =>\n    obtain ⟨ne1, ne2, e1, e2, e3, e4⟩ := ok\n    exact (h.no4 ne1 ne2 e1 e2 e3 e4).elim\n  | cycle6 x y w a b c =>\n    obtain ⟨ne1, ne2, ne3, ne4, e1, e2, e3, e4, e5, e6⟩ := ok\n    exact (h.no6 ne1 ne2 ne3 ne4 e1 e2 e3 e4 e5 e6).elim\n  | cycle8 x y u v a b c d =>\n    obtain ⟨ne1, ne2, ne3, ne4, ne5, ne6, e1, e2, e3, e4, e5, e6, e7, e8⟩ := ok\n    exact (h.no8 ne1 ne2 ne3 ne4 ne5 ne6 e1 e2 e3 e4 e5 e6 e7 e8).elim\n  | model p q k => exact ⟨perm p, perm q, k, ok⟩\n')
    out.append('private def badRules : Array Rule :=\n  #['+',\n    '.join(
        '.'+kind+' '+' '.join(map(str,args)) for kind,args,_,_ in rules)+']')
    out.append(f'''private def decodeRule (v : Nat) : Rule :=
  if v < {len(rules)} then badRules[v]?.getD (.emptyR 0) else
    let n := v - {len(rules)}
    .model ⟨(n / 24) % 24, Nat.mod_lt _ (by decide)⟩ ⟨n % 24, Nat.mod_lt _ (by decide)⟩
      ⟨(n / 576) % 22, Nat.mod_lt _ (by decide)⟩''')
    for high in range(256):
        out.append(f'private def data{high} : Array Nat := '+arr(table[256*high+i] for i in range(256)))
    out.append('private def pages : Array (Array Nat) := '+arr(f'data{i}' for i in range(256)))
    out.append('''private def witness (a b c d : Fin 16) : Rule :=
  let page := pages[c.val + 16 * d.val]?.getD #[]
  decodeRule (page[a.val + 16 * b.val]?.getD 0)

private abbrev RowCheck (a b c d : Fin 16) : Prop :=
  Matches (readRows a b c d) (witness a b c d)''')
    for d in range(16):
        for c in range(16):
            out.append(f'private theorem block{d}_{c} : ∀ a b : Fin 16, RowCheck a b {c} {d} := by decide')
        out.append(f'private theorem slab{d} (a b c : Fin 16) : RowCheck a b c {d} := by\n  fin_cases c\n'+
                   '\n'.join(f'  · exact block{d}_{c} a b' for c in range(16)))
    out.append('private theorem complete (a b c d : Fin 16) : RowCheck a b c d := by\n  fin_cases d\n'+
               '\n'.join(f'  · exact slab{d} a b c' for d in range(16)))
    out.append('''theorem covers {M : Block} (h : TailLaws M) : InCatalogue M := by
  have ok := complete (rowCode (M 0)) (rowCode (M 1)) (rowCode (M 2)) (rowCode (M 3))
  unfold RowCheck at ok
  rw [readRows_exact] at ok
  exact matched h _ ok

/-- The canonical tree can be chosen with one of the 22 residual masks. -/
theorem normalizeInCatalogue {R : Fin 35 → Fin 35 → Bool} (h : ValidInc 35 R) :
    ∃ σ τ : Equiv.Perm (Fin 35), ∃ k : Fin 22,
      let S := fun x z => R (σ x) (τ z)
      ValidInc 35 S ∧ HasTree 35 S ∧ tailBlock S = maskBlock (rep k) := by
  obtain ⟨σ, τ, hs, ht, _, _⟩ := normalize35 h
  obtain ⟨p, q, k, imageEq⟩ := covers (tailLaws hs ht)
  refine ⟨(liftTail4 p).trans σ, (liftTail4 q).trans τ, k,
    hs.perm (liftTail4 p) (liftTail4 q), hasTree_liftTail4 ht p q, ?_⟩
  funext i j
  exact (tailBlock_relabel (fun x z => R (σ x) (τ z)) p q i j).trans (imageEq i j)

end Erdos64Cage35.TailCatalogue
''')
    text = '\n\n'.join(out)
    (HERE/'TailCatalogue.lean').write_text(text)
    receipt = {'labelled_masks':65536, 'classified':len(witnesses), 'representatives':REPS,
               'rule_counts':counts, 'rules':len(rules), 'source_sha256':hashlib.sha256(text.encode()).hexdigest()}
    (HERE/'tail-catalogue-generation.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(receipt)

if __name__ == '__main__':
    main()
