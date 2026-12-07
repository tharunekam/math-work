"""Build one private candidate without changing the registered statement or numeric rows."""
from pathlib import Path
import argparse,re,json,hashlib
d=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--operand-source',type=Path,default=d.parents[1]/'operand-prefix/proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.lean')
parser.add_argument('--output-dir',type=Path,default=d/'word-candidate')
args=parser.parse_args()
first=args.operand_source
original=first.read_text()
modules=['PackedWordLanes','WordCountBlock','WideWordCount','ByteWordCount','WordMaskQuotient','WordMaskFast','WordRankWindow','WordCountComplete','WordCountChunked']
def clean(text):
    text=re.sub(r'^module\n','',text)
    text=re.sub(r'^(public )?import .+\n','',text,flags=re.M)
    text=re.sub(r'^@\[expose\] public section\n','',text,flags=re.M)
    text=re.sub(r'^#print axioms .+\n?','',text,flags=re.M)
    return text.strip()
rank=(d/'PrefixPlaneSums.lean').read_text()
rank_def=rank[rank.index('def rank '):rank.index('/-- Add the selected')]
rank_zero=rank[rank.index('theorem rank_zero '):rank.index('theorem carry_identity ')]
header='namespace W844.PrefixPlaneSums\n'+rank_def+rank_zero+'end W844.PrefixPlaneSums\n'
selected=header+'\n\n'+'\n\n'.join(clean((d/(n+'.lean')).read_text()) for n in modules)
start='namespace W844MiddleSlice4_1.FixedPlanes'
assert original.count(start)==1
candidate=original.replace(start,selected+'\n\n'+start,1)
a=candidate.index('private noncomputable def planePop ')
b=candidate.index('private noncomputable def planeChunk ',a)
bridge='''private theorem word_rank_eq (mask n : ℕ) :
    W844.PrefixPlaneSums.rank mask n = H2Pop.cntBits mask n := by
  induction n with
  | zero => simp [W844.PrefixPlaneSums.rank, H2Pop.cntBits]
  | succ n ih =>
    change W844.PrefixPlaneSums.rank mask n + (mask.testBit n).toNat = _
    rw [ih]
    simp only [H2Pop.cntBits, Finset.card_filter, Finset.sum_range_succ]
    cases mask.testBit n <;> rfl

private noncomputable def planePop (z n : ℕ) : ℕ :=
  if n ≤ 524286 then W844.PackedWordLanes.packedCount z n else H1P2E.ecnt z n

private theorem planePop_eq {z n : ℕ} (hz : z < 2^n) :
    planePop z n = H1P2E.ecnt z n := by
  unfold planePop
  split
  · rename_i h
    rw [W844.PackedWordLanes.packedCount_eq, word_rank_eq,
      H1P2E.ecnt_spec (N := n) hz h le_rfl]
  · rfl

'''
candidate=candidate[:a]+bridge+candidate[b:]
assert candidate.count('theorem delta')==original.count('theorem delta')==30
for term in ['sorry','admit','native_decide']:assert term not in candidate
assert candidate.split('namespace W844Interval4_1',1)[1]==original.split('namespace W844Interval4_1',1)[1]
raw=candidate.encode()
out=args.output_dir/'proofs'/first.name
out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(raw)
native_ok = True
for name in ['PrefixPlaneSums'] + modules:
    report = json.loads((d / (name + '.receipt.json')).read_text())
    digest = hashlib.sha256((d / (name + '.lean')).read_bytes()).hexdigest()
    native_ok = native_ok and report['exit'] == 0 and report['source_sha256'] == digest
kernel_status = ('Native Lean accepted all ten general modules with standard axioms'
                 if native_ok else 'Awaiting the exact current general-module receipts')
info={'candidate':out.relative_to(args.output_dir).as_posix(),'bytes':len(raw),'source_sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\x00'+raw).hexdigest(),'canonical_target':'proofs/'+first.name,'numeric_tail_equal_to_operand_source':True,'original_numeric_checkpoints':30,'source_modules':[{ 'module':n, 'source_sha256':hashlib.sha256((d/(n+'.lean')).read_bytes()).hexdigest()} for n in ['PrefixPlaneSums']+modules],'kernel_status':kernel_status,'status':'The exact registered file awaits the original canonical checker'}
(args.output_dir/'manifest.json').write_text(json.dumps(info,indent=2)+'\n')
print(json.dumps(info),flush=True)
