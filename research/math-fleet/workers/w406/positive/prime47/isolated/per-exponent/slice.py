"""Isolate each exponent pair in the twelve original prime-103 row checks."""
from pathlib import Path
import hashlib,json,re,sys
folder=Path(__file__).resolve().parent
base=Path(sys.argv[1])
s=base.read_text()
def blob(t):
    b=t.encode();return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
b0=blob(s)
assert len(s.encode())==13050 and 'CompactTail103' in s
header=s[:s.index('set_option maxRecDepth 32768 in')]
header=header[:header.index('private theorem fromFinite')]+header[header.index('private abbrev family'):]
footer=s[s.index('theorem witness'):]
# The global row's proper family is unchanged. A slice checks one concrete k,j and just U⊆X.
support="""
private abbrev slice (X : Finset ℕ) (P : Finset ℕ → Prop) (d : DecidablePred P) :=
  (X.powerset.filter (fun U => @decide (P U) (d U) = false)).card = 0

private theorem ofSlice (X : Finset ℕ) (P : Finset ℕ → Prop) (d : DecidablePred P)
    (passed : slice X P d) : ∀ U ∈ X.powerset, P U := by
  intro U member
  have ht : @decide (P U) (d U) = true := by
    cases h : @decide (P U) (d U) with
    | true => rfl
    | false =>
      have hit : U ∈ X.powerset.filter (fun u => @decide (P u) (d u) = false) :=
        Finset.mem_filter.mpr ⟨member,h⟩
      exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,hit⟩)) passed)
  exact @of_decide_eq_true _ (d U) ht

private abbrev entry (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
private abbrev specialCase (b z H j : ℕ) (U : Finset ℕ) : Prop :=
  let q:=entry 1 j U
  1 ≤ j → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime
private abbrev priceCase (z H : ℕ) (cost : ℕ → ℚ) (rate : ℚ) (k j : ℕ) (U : Finset ℕ) : Prop :=
  let q:=entry k j U
  1 ≤ k → z ≤ q → q ≤ H → q.Prime → j≠0 ∨ U.Nonempty →
    2/((q:ℚ)-1) ≤ (j:ℚ)*rate+∑f∈U,cost f
private abbrev edgeCase (l b c D : ℕ) (X : Finset ℕ) (z k j : ℕ) (U : Finset ℕ) : Prop :=
  let y:=entry k j U
  1 ≤ k → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
    family l y (c-j) (D*2^k) (insert y (X \\ U))
private def protect (p : Prop) (d : Decidable p)
    (h : PLift p := by constructor; exact @of_decide_eq_true p d (by decide +kernel)) :
    PLift p := h
"""
old=s[s.index('set_option maxRecDepth 32768 in'):s.index('theorem witness')]
start='set_option maxRecDepth 32768 in\nset_option maxHeartbeats 10000000 in\nprivate noncomputable def checkedAt'
blocks=old.split(start)[1:]
assert len(blocks)==12
out=[header,support]
def allfin(items):
    val='(fun i => Fin.elim0 i)'
    for it in reversed(items):
        val=f'(Fin.cases {it} {val})'
    return val
meta=[]
rowre=re.compile(r"(\d+) :\s*PLift \(requiredRow (\d+) (\d+) (\d+) (\d+) (\{[^}]+\})\) := ⟨by\s*refine Or.inr ⟨(\d+), (\d+), (\d+),\s*\((fun [^\n]+)\), \(([^,\n]+) : ℚ\),")
for ix,oldblock in enumerate(blocks):
    matched=rowre.match(oldblock)
    if not matched: raise ValueError(oldblock[:500])
    n,l,b,c,D,X,z,H,e,cost,rate=matched.groups()
    l,b,c,D,z,H,e=map(int,(l,b,c,D,z,H,e))
    xs='xs'+str(ix);cn='cost'+str(ix);rn='rate'+str(ix)
    out += [f'private abbrev {xs} : Finset ℕ := {X}\nprivate abbrev {cn} : ℕ → ℚ := {cost}\nprivate abbrev {rn} : ℚ := {rate}\n']
    cols={}
    for kind,domk,domj,fun in [('special',1,c+2,f'specialCase {b} {z} {H}'),('price',(H+1).bit_length(),c+1,f'priceCase {z} {H} {cn} {rn}'),('edge',(z+1).bit_length(),c+1,f'edgeCase {l} {b} {c} {D} {xs} {z}')]:
        if kind=='edge' and z==b+1:
            continue
        matrix=[]
        for k in range(domk):
            cells=[]
            for j in range(domj):
                idx=(f'{ix}_{kind}_{k}_{j}');args=(f'{fun} {j}' if kind=='special' else f'{fun} {k} {j}')
                sig=f'slice {xs} ({args}) (fun _ => inferInstance)'
                out.append(f'private noncomputable def cert{idx} := protect ({sig}) inferInstance\n')
                cells.append(f'(ofSlice {xs} ({args}) (fun _ => inferInstance) cert{idx}.down)')
            matrix.append(allfin(cells))
        result=matrix[0] if kind=='special' else allfin(matrix)
        bind=f'∀ j : Fin {domj}, ∀ U∈{xs}.powerset, {fun} j U' if kind=='special' else f'∀ k : Fin {domk}, ∀ j : Fin {domj}, ∀ U∈{xs}.powerset, {fun} k j U'
        out.append(f'private theorem {kind}{ix} : {bind} :=\n  {result}\n')
        cols[kind]=domk*domj
    checks=['by decide +kernel']*9
    checks[6]=f'special{ix}';checks[7]=f'price{ix}'
    tail=f'edge{ix}' if 'edge' in cols else 'by intro k j U hU; dsimp only; intro hk hlo hhi hp hx; omega'
    out.append(f'private noncomputable def checkedAt{n} : PLift (requiredRow {l} {b} {c} {D} {xs}) := ⟨by\n'
      f'  refine Or.inr ⟨{z},{H},{e},{cn},{rn},\n    '+',\n    '.join([*checks,tail])+'⟩⟩\n')
    meta.append({'original_state':int(n),'l':l,'b':b,'c':c,'D':D,'slices':cols})
out.append(footer)
result='\n'.join(out)
assert result.count('private noncomputable def checkedAt')==12 and len(result.encode())<524288
(folder/'Sliced103.lean').write_text(result)
(folder/'slices.json').write_text(json.dumps({'base_git_blob':b0,'output_git_blob':blob(result),
    'bytes':len(result.encode()),'sha256':hashlib.sha256(result.encode()).hexdigest(),'rows':meta,
    'count':sum(sum(r['slices'].values()) for r in meta)},indent=2)+'\n')
