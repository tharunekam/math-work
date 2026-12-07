"""Construct the successor decidability dictionary from the twelve exact original state predicates."""
from pathlib import Path
import re,json,hashlib
folder=Path(__file__).resolve().parent
src=(folder/'DivisorSlices103.lean').read_text()
basehash=hashlib.sha256(src.encode()).hexdigest()
family=src[src.index('private abbrev family ('):src.index('private abbrev requiredRow (')]
states=re.findall(r'\(l = (\d+) ∧ b = (\d+) ∧ c = (\d+) ∧ D = (\d+) ∧ X = (\{[\d,]+\})\)',family)
assert len(states)==12
rows=[f'(sameState l b c D X {a} {n} {c} {d} {xs})' for a,n,c,d,xs in states]
expr=rows[-1]
for item in reversed(rows[:-1]):expr=f'(orChoice {item}\n    {expr})'
support=r"""
private def sameState (l b c D : ℕ) (X : Finset ℕ)
    (l' b' c' D' : ℕ) (X' : Finset ℕ) :
    Decidable (l=l' ∧ b=b' ∧ c=c' ∧ D=D' ∧ X=X') := inferInstance

private def orChoice {p q : Prop} (hp : Decidable p) (hq : Decidable q) : Decidable (p ∨ q) :=
  match hp with
  | isTrue h => isTrue (Or.inl h)
  | isFalse h => match hq with
    | isTrue h' => isTrue (Or.inr h')
    | isFalse h' => isFalse (fun v => v.elim h h')

private def familyDecision (l b c D : ℕ) (X : Finset ℕ) : Decidable (family l b c D X) :=
  """+expr+"\n"
mark='private abbrev requiredRow ('
src=src.replace(mark,support+'\n'+mark,1)
mark='private theorem specialSlice ('
decision=r"""
private def edgeEvidenceDecision (l b c D : ℕ) (X : Finset ℕ) (z k j : ℕ) (U : Finset ℕ) :
    Decidable (edgeEvidence l b c D X z k j U) := by
  let y := entry k j U
  letI : Decidable (family l y (c-j) (D*2^k) (insert y (X \ U))) :=
    familyDecision l y (c-j) (D*2^k) (insert y (X \ U))
  change Decidable (1 ≤ k → b<y → y<z → y∉({23,137,547}:Finset ℕ) →
    composite divisorBank y = true ∨ family l y (c-j) (D*2^k) (insert y (X \ U)))
  infer_instance

"""
src=src.replace(mark,decision+mark,1)
pattern=r'\(edgeEvidence ([^\n()]+)\) \(fun _ => inferInstance\)'
src,n=re.subn(pattern,r'(edgeEvidence \1) (edgeEvidenceDecision \1)',src)
expected=sum(i['slices'].get('edge',0) for i in json.loads((folder/'slices.json').read_text())['rows'])
assert n==expected+1,(n,expected)
root_choice = "  refine ⟨family, by decide +kernel, ?_, ?_⟩"
assert src.count(root_choice) == 1
src = src.replace(root_choice, "  refine ⟨family, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩")
out=folder/'Decidable103.lean';out.write_text(src)
bits=src.encode()
rec={'input_sha256':basehash,'output_sha256':hashlib.sha256(bits).hexdigest(),
     'bytes':len(bits),'blob':hashlib.sha1(f'blob {len(bits)}\0'.encode()+bits).hexdigest(),
     'state_tuples':len(states),'edge_slices':expected,'count_with_generic_bridge':n,
     'diagnostic':'The original unrolled split source had 44 observed Lean failure records for the successor Decidable; its price and modular slices elaborated before those errors.',
     'remaining':'Native verification on the exact registered source.'}
(folder/'explicit-decisions.json').write_text(json.dumps(rec,indent=2)+'\n')
proj=(folder/'RegisteredProjection.lean').read_text().split('open Finset\n')[0]
frag=src[src.index('open Finset\n'):src.index('private abbrev xs0')]+r'''
private example (l b c D z k j : ℕ) (X U : Finset ℕ) :
    Decidable (edgeEvidence l b c D X z k j U) :=
  edgeEvidenceDecision l b c D X z k j U

#print axioms edgeSlice
#print axioms priceSlice
#print axioms mersenneOf
end MathFleet.W406.CompactTail103
'''
frag=frag.replace('private example','example')
(folder/'ExplicitDecisionPilot.lean').write_text(proj+frag)
print(json.dumps(rec))

