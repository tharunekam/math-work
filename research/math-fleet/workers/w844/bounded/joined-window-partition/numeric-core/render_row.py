from pathlib import Path
import json, re, ast, sys
sys.set_int_max_str_digits(0)
p=Path(__file__).resolve().parent
rows=json.loads((p/'two-segment-arrays.json').read_text());source=(p/'JoinedNumericCore.lean').read_text()
ml=ast.literal_eval(re.search(r"^def MLm : List ℕ := (\[[^\n]+\])",source,re.M)[1])
assert len(rows)==2 and all(len(r['stages'])==9 for r in rows)
for a,b in zip(*[r['stages'] for r in rows],strict=True):assert a[:2]==b[:2]
def signed(v):return '('+str(v)+' : ℤ)'
parts=["""module
public import JoinedSegmentSplit

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

/-! The two consecutive 32,768-position segments from the registered first
middle-window subinterval. The sixteen arithmetic witnesses use the same
prime list, rough masks and signed rank changes as the original evaluator. -/
namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
"""]
for i in range(8):
 st=rows[0]['stages'];a=st[i][0];b=st[i+1][0];part=ml[a:b]
 parts.append('private def g'+str(i)+' : List ℕ := ['+','.join(map(str,part))+']')
 parts.append('private def rough'+str(i+1)+' : ℕ := 0x'+st[i+1][1])
parts.append('private def rest8 : List ℕ := []')
for i in reversed(range(8)):parts.append(f'private def rest{i} : List ℕ := g{i} ++ rest{i+1}')
parts.append('private theorem complete_primes : MLm = rest0 := by decide +kernel')
parts.append('private noncomputable abbrev raw (A : ℕ) (ps : List ℕ) (rough mask : ℕ) := Joined.evaluate 31110 A 32768 (Prepared.rows 30110134441897 31110 32768 PLm NLm ps rough) mask')
for j,row in enumerate(rows):
 A=row['A'];states=row['stages'];total=row['delta']
 for i in range(8):
  ix,nr,nm,c=states[i+1]
  count=c-states[i][3]
  r='RLm' if i==0 else f'rough{i}'
  m='(2^32768-1)' if i==0 else f'mask{j}_{i}'
  parts.append(f'private def mask{j}_{i+1} : ℕ := 0x'+nm)
  parts.append(f'set_option maxRecDepth 200000 in\nset_option maxHeartbeats 4000000 in\nprivate noncomputable def check{j}_{i} : PLift (block 30110134441897 31110 {A} 32768 PLm NLm g{i} {r} {m} = ⟨rough{i+1}, mask{j}_{i+1}, {signed(count)}, false⟩) := ⟨by decide +kernel⟩')
 parts.append(f'private theorem tail{j}_8 : raw {A} rest8 rough8 mask{j}_8 = 0 := rfl')
 for i in reversed(range(8)):
  count=states[i+1][3]-states[i][3]; rem=total-states[i][3];fut=total-states[i+1][3]
  r='RLm' if i==0 else f'rough{i}'; m='(2^32768-1)' if i==0 else f'mask{j}_{i}'
  parts.append(f"""private theorem tail{j}_{i} : raw {A} rest{i} {r} {m} = {signed(rem)} :=
  (continue_block 30110134441897 31110 {A} 32768 PLm NLm g{i} rest{i+1}
    {r} {m} rough{i+1} mask{j}_{i+1} {signed(count)} check{j}_{i}.down).trans
      (congrArg (fun q : ℤ => {signed(count)} + q) tail{j}_{i+1})""")
 parts.append(f'''theorem segment_{A} : raw {A} MLm RLm (2^32768-1) = {signed(total)} := by
  rw [complete_primes]
  exact tail{j}_0''')
parts.append("""theorem registered_total : Joined.run 32768 2 983040 = (-7005722071 : ℤ) := by
  change raw 983040 MLm RLm (2^32768-1) +
    (raw 1015808 MLm RLm (2^32768-1) + 0) = _
  rw [segment_983040, segment_1015808]
  decide

end W844MiddleSlice4_1.RowCertificate

#print axioms W844MiddleSlice4_1.RowCertificate.segment_983040
#print axioms W844MiddleSlice4_1.RowCertificate.segment_1015808
#print axioms W844MiddleSlice4_1.RowCertificate.registered_total
""")
out='\n\n'.join(parts)
(p/'JoinedTwoSegmentCertificate.lean').write_text(out)
print(len(out.encode()),len(parts))
