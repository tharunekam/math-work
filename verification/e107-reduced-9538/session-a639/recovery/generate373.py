import json,pathlib
p=pathlib.Path('a639-case-373')
rows=json.loads((p/'base373.json').read_bytes())
payload=json.loads((p/'pruned373.json').read_bytes())
parents=payload['parents']
masks=[]
for row in rows+[[a] for a in payload['units']]:
 a=b=0
 for lit in row:
  if lit&1: b|=1<<(lit//2)
  else:a|=1<<(lit//2)
 masks.append((a,b))
start=len(masks)
coded=[]
for ints in parents:
 a,b=masks[ints[0]]
 code=[]
 for i in ints[1:]:
  u,v=masks[i]
  m=a&v
  reverse=not m
  if reverse:m=u&b
  t=max(m.bit_length()-1,0)
  if reverse: a,b=(u^(1<<t))|a,v|(b^(1<<t))
  else: a,b=(a^(1<<t))|u,b|(v^(1<<t))
  code.append((i,reverse,t))
 masks.append((a,b))
 coded.append(code)
assert masks[-1]==(0,0)

learn=json.loads((p/'learned373.json').read_bytes())
assert len(learn)==1499
def pack(l,n):
 z=0
 for x in reversed(l):
  assert 0<=x<2**n
  z=(z<<n)|x
 return z
def hx(n):return f'0x{n:x}'
out=['''import CopyCore

/- Numerical refutation of one admissible word, index 373.
   Session sess-20261210-0037-a639. The original solver, geometry, encoding,
   selected-row bridge and resolution soundness proofs retain their credits.
   Every predicted row is checked before use. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace E107Bounded373A639

open Fleet107 OMA.E107CompactProof
open E107Optimized.LazyResolution

private def basis : DB :=
  E107Optimized.LazyResolution.caseDB (ofReader 9538 packedClause) (E107Copy91.unitsAt 373)

private def unpack : Nat → Nat → Clause
  | 0, _ => Fleet107.empty
  | n + 1, z =>
    let w := z &&& 4095
    if w = 0 then Fleet107.empty else
      let c := unpack n (z >>> 12)
      let mask := (1 : Nat) <<< ((w - 1) / 2)
      if w % 2 = 1 then ⟨c.pos ||| mask, c.neg⟩ else ⟨c.pos, c.neg ||| mask⟩

private def chunk (i : Nat) : Nat × Nat :=''']
for offset in range(0,len(learn),64):
 starts=[]; body=[]
 for row in learn[offset:offset+64]:
  starts.append(len(body))
  body.extend([l+1 for l in row]+[0])
 out.append('  if i = %d then (%s, %s) else'%(offset//64,hx(pack(starts,12)),hx(pack(body,12))))
out.append('''  (0, 0)

private def predicted (i : Nat) : Clause :=
  let pair := chunk (i / 64)
  let pos := (pair.1 >>> (12 * (i % 64))) &&& 4095
  unpack 72 (pair.2 >>> (12 * pos))

private def atId (i : Nat) : Clause :=
  if i < 9552 then E107Optimized.LazyResolution.read basis i else predicted (i - 9552)

private def Known (v : Nat → Bool) (k : Nat) : Prop :=
  ∀ i, i < k → (atId i).Holds v

private def fetch (k i : Nat) : Clause :=
  if i < k then atId i else Fleet107.taut

private theorem fetch_holds {v : Nat → Bool} {k : Nat} (h : Known v k) (i : Nat) :
    (fetch k i).Holds v := by
  unfold fetch
  split
  · exact h i (by assumption)
  · exact Fleet107.holds_taut v

/- A cut stores a 14-bit parent, an orientation bit and an 11-bit variable.
   Soundness of a cut needs no assumption about the choice of variable. -/
private def chain (k : Nat) : Nat → Nat → Clause → Clause
  | 0, _, c => c
  | n + 1, z, c =>
    let d := fetch k (z &&& 16383)
    let p := (z >>> 15) &&& 2047
    let e := if z &&& 16384 = 0 then c.cut d p else d.cut c p
    chain k n (z >>> 26) e

private theorem chain_holds {v : Nat → Bool} {k : Nat} (h : Known v k)
    (n z : Nat) (c : Clause) (hc : c.Holds v) : (chain k n z c).Holds v := by
  induction n generalizing z c with
  | zero => exact hc
  | succ n ih =>
    rw [chain]
    apply ih
    split
    · exact Clause.holds_cut _ hc (fetch_holds h _)
    · exact Clause.holds_cut _ (fetch_holds h _) hc

private def result (k z : Nat) : Clause :=
  chain k ((z >>> 14) &&& 511) (z >>> 23) (fetch k (z &&& 16383))

private def checks : Nat → List Nat → Bool
  | _, [] => true
  | k, z :: zs => decide (result k z = atId k) && checks (k + 1) zs

private theorem extend {v : Nat → Bool} {k : Nat} {zs : List Nat}
    (h : Known v k) (ok : checks k zs = true) : Known v (k + zs.length) := by
  induction zs generalizing k with
  | nil => exact h
  | cons z zs ih =>
    simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hk : Known v (k + 1) := by
      intro i hi
      by_cases lt : i < k
      · exact h i lt
      · have eq : i = k := by omega
        rw [eq, ← ok.1]
        exact chain_holds h _ _ _ (fetch_holds h _)
    have eq : k + (z :: zs).length = k + 1 + zs.length := by
      rw [List.length_cons]
      omega
    rw [eq]
    exact ih hk ok.2
''')
cert=[]
for j in range(0,len(coded),32):
 label=j//32
 group=coded[j:j+32]
 out.append(f'private def rows{label} : List Nat := [')
 for k,ops in enumerate(group,j):
  t=pack([i+int(rev)*16384+(piv<<15) for i,rev,piv in ops],26)
  q=parents[k][0]+(len(ops)<<14)+(t<<23)
  out.append('  '+hx(q)+(',' if k<j+len(group)-1 else ']'))
 out.append(f'private theorem ok{label} : checks {9552+j} rows{label} = true := by decide +kernel\n')
 cert.append(f'  have h{label+1} : Known v {9552+j+len(group)} := extend h{label} ok{label}')
out.append('''private theorem terminal : atId 11050 = Fleet107.empty := by decide +kernel

theorem refuted : E107Copy91.Refuted 373 := by
  intro v hd
  have hv : E107Optimized.LazyResolution.Valid v basis :=
    valid_of_reader_case hd packedRows_eq
  have h0 : Known v 9552 := by
    intro i hi
    unfold atId
    rw [if_pos hi]
    exact E107Optimized.LazyResolution.holds_read hv i''')
out.extend(cert)
out.append(f'''  have he := h{len(cert)} 11050 (by decide)
  rw [terminal] at he
  exact Fleet107.no_empty he

end E107Bounded373A639
''')
lean='\n'.join(out)
(p/'E107Bounded373A639.lean').write_text(lean)
print('bytes',len(lean.encode()),'blocks',len(cert))

