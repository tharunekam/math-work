"""Recover literal window data and candidate encodings from the immutable reduction."""
from pathlib import Path
from hashlib import sha1
import json,re
p=Path(__file__).resolve().parent
src=p.parent/'first-four-scope/OeisA247824.conjecture_2.R2.H4.R2.lean'
raw=src.read_bytes();assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='441b89e55cdd0707b8abc118f388946bbb8711c5'
text=raw.decode()
groups=[[(int(a),int(b)) for a,b in re.findall(r'\((\d+),(\d+)\)',segment)] for segment in re.findall(r'∀ t ∈ \(\[(.*?)\] : List \(ℕ × ℕ\)\)',text.split('def H3 : Prop :=')[1].split('theorem main :')[0],re.S)]
assert list(map(len,groups))==[19,8,21,1,8,6,15,4]
slopes=[17,19,22,23,25,26,29];counts=[5439846,30841326,473516370,1217243858,8190661670,21351698638,382482495196]
cases=[tuple(map(int,v)) for v in re.findall(r'no_match count \(e:=(\d+)\) \(q:=(\d+)\) \(a:=(\d+)\) \(delta:=(\d+)\) \(required:=(\d+)\)',text)]
assert len(cases)==82
def pairs(seq):return '['+', '.join(f'({a}, {b})' for a,b in seq)+']'
deflist=lambda n,v: f'def {n} : List (Nat × Nat) :=\n  '+pairs(v)+'\n'
ranks=[]; rows=[]
out='import Init\n\nnamespace W844SevenGroups\n\n'
for k,g,c in zip(slopes,groups,counts):
    gd=[z for z in cases if z[0]%32==k];assert [(z[1],z[3]) for z in gd]==g
    for (q,d),(e,_,a,_,req) in zip(g,gd):
        assert a==g[0][0] and q==k*(e//32+1322164)-20868473 and c+d!=e//32 and e//32==req+d
        rows.append((e,q,c+d));ranks.append((q,c+d))
    out+=deflist('window'+str(k),g)+'\n'
assert len(ranks)==len(set(ranks))==78
out+=deflist('exactPairs',ranks)+'\n'
out+='def candidates : List (Nat × Nat × Nat) :=\n  ['+', '.join(f'({e}, {q}, {v})' for e,q,v in rows)+']\n\n'
out+='''
def Correct (count : Nat → Nat) (pairs : List (Nat × Nat)) : Prop :=
  ∀ t ∈ pairs, count t.1 = t.2

private def shifted (v : Nat) (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  xs.map fun t => (t.1, v + t.2)

private theorem translate {count : Nat → Nat} {a v : Nat} {xs : List (Nat × Nat)}
    (hv : count a = v) (hw : ∀ t ∈ xs, count t.1 = count a + t.2) :
    Correct count (shifted v xs) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact (hw u hu).trans (congrArg (fun n => n + u.2) hv)

private theorem append {count : Nat → Nat} {xs ys : List (Nat × Nat)}
    (hx : Correct count xs) (hy : Correct count ys) : Correct count (xs ++ ys) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hx t h
  · exact hy t h

set_option maxRecDepth 4000 in
theorem checked_counts (count : Nat → Nat)
'''
for k,c,g in zip(slopes,counts,groups):out+=f'    (a{k} : count {g[0][0]} = {c})\n'
for k,g in zip(slopes,groups):out+=f'    (w{k} : ∀ t ∈ window{k}, count t.1 = count {g[0][0]} + t.2)\n'
out+='    : Correct count exactPairs := by\n'
for k in slopes:out+=f'  have g{k} := translate a{k} w{k}\n'
out+='  exact '+''.join('append g'+str(k)+' (' for k in slopes[:-1])+f'g{slopes[-1]}'+')'*(len(slopes)-1)+'\n'
out+='''
def encoded : List Nat := candidates.map Prod.fst

theorem length_encoded : encoded.length = 78 := by decide
theorem length_counts : exactPairs.length = 78 := by decide

private def agrees (t : Nat × Nat × Nat) : Bool :=
  decide (t.2.1 = (t.1 % 32) * (t.1 / 32 + 1322164) - 20868473 ∧
          t.2.2 ≠ t.1 / 32 ∧ (t.2.1, t.2.2) ∈ exactPairs)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem checked_rows : candidates.all agrees = true := by decide

theorem exclusions (count : Nat → Nat) (hc : Correct count exactPairs) :
    ∀ e ∈ encoded, count ((e%32)*(e/32+1322164)-20868473) ≠ e/32 := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  have h := List.all_eq_true.mp checked_rows t ht
  change decide _ = true at h
  obtain ⟨arg, different, mem⟩ := of_decide_eq_true h
  rw [← arg]
  exact (hc _ mem) ▸ different

end W844SevenGroups

#print axioms W844SevenGroups.checked_counts
#print axioms W844SevenGroups.exclusions
'''
(p/'W844SevenGroups.lean').write_text(out)
(p/'ranks.json').write_text(json.dumps({'reduction_blob':'441b89e55cdd0707b8abc118f388946bbb8711c5','slopes':slopes,'absolute':counts,'candidates':rows},indent=2)+'\n')
