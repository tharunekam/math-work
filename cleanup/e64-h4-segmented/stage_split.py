from pathlib import Path
from hashlib import sha256
import sys,re,zipfile
root=Path(sys.argv[1]);can=root/'canonical';area=root/'harness/cleanup/e64-h4-segmented';out=root/'result/h4-split';out.mkdir(parents=True,exist_ok=True)
p='Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R2';rid=p+'.H4.R1';pns='OMA.R_'+p.replace('.','_');ns='OMA.R_'+rid.replace('.','_')
def pin(path,h):
 b=path.read_bytes();assert sha256(b).hexdigest()==h,(path,sha256(b).hexdigest());return b.decode()
parent=pin(area/'ExactR2ForSplit.lean','a04a9000f335261e0ba844876b83555bff4a986eaf1728b9863047ff01d825a1')
red=pin(area/'SplitReduction.lean','1d2ce9a05c9bdf440eb68ae96ae97529c62d23754d8d3c48a67a15eac267a9ee')
raw=pin(root/'harness/research/math-fleet/workers/w9061608/path-reduction/repair-h4/Candidate.lean','5012c89105e5a68726981349496645ba3187a335b6cc4fe43dac8c4b1fe049b8')
support=pin(area/'BlockSupport.lean','f6bc8bdd9e2617adbb78703e2b1a56b931a6bd11e03034e455cade5b4d57c6b2')
first='namespace W402.LongestPath.Fixed.P';end='end W402.LongestPath.Fixed.BlockPlanData';prefix=raw[:raw.index(first+'13\n')];parts=[]
for n in range(13,16):
 a=raw.index(first+str(n)+'\n');e=raw.index('end W402.LongestPath.Fixed.P'+str(n),a)+len('end W402.LongestPath.Fixed.P'+str(n))
 block,k=re.subn(rf'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem checked : \(packet\.visit {n}\)\.isSome = true := by\n  decide \+kernel\n\n','',raw[a:e]);assert k==1;parts.append(block+'\n')
plan14=pin(area/'Plan14.leanpart','73cc7f3c07031fc3de77afc8168322e890b67143ca8fdf1695b8b2a5668a96bc');case14=pin(area/'Case14.leanpart','93aa70fa526f1bf3f279c3f04a0c4c0f1bc1cdc0949e2f4f618a722f30d96611')
with zipfile.ZipFile(area/'Order15.zip') as z:
 plan15=z.read('Plan15.leanpart');case15=z.read('Case15.leanpart')
assert sha256(plan15).hexdigest()=='c064fd091b673e28bf50442661beb246a00139052ccb16156bf8486eb0df51f1'
assert sha256(case15).hexdigest()=='ba3586251c6aaedf76b11de4290e4b6f93a6dc0890e5d9cfe7e0f0457e087bb0'
support=support.replace(end,plan14+'\n'+plan15.decode()+'\n'+end,1)
case13=(area/'SplitCase13.leanpart').read_text(encoding='utf8')
terminal='''namespace W402.LongestPath.Fixed.BlockPlanData
open W402.LongestPath
open SimpleGraph

theorem segmented_interval {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (rules : Restrictions G a b) (order : Nat)
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ order)
    (lo : 13 ≤ order) (hi : order ≤ 15) :
    ¬ Nonempty (((PackedBoard.pack (pathDiagram order)).diagram).Real G.Adj (fun v => G.degree v)) := by
  interval_cases order
  · exact segmented_order13 G rules maximal
  · exact segmented_order14 G rules maximal
  · exact segmented_order15 G rules maximal

end W402.LongestPath.Fixed.BlockPlanData

'''
sol=raw[raw.index('open SimpleGraph W402.LongestPath W402.LongestPath.Fixed\n\nopen W9061608.PathCases'):]
sol=sol.replace('open W9061608.PathCases','open W402.LongestPath.Fixed.BlockPlanData',1).replace(f'theorem OMA.solution : {pns}.H4',f'theorem OMA.solution : {ns}.H1',1)
a=sol.index('  have verified := archive_checked');sol=sol[:a]+'''  exact segmented_interval K rules xs.length maximal lo hi
    (PackedBoard.real_pack (simple.length_le_card.trans bound) placed)
'''
proof=(prefix+'\n'.join(parts)+'\n'+support+'\n'+case13+'\n'+re.sub(r'^#print axioms .*\n','',case14,flags=re.M)+re.sub(r'^#print axioms .*\n','',case15.decode(),flags=re.M)+terminal+sol).replace('import OMAReductions.R_'+p.replace('.','_')+'\n','import OMAReductions.R_'+rid.replace('.','_')+'\n',1)
assert sha256(proof.encode()).hexdigest()=='ada3a351aecdf8c377a15b8b1a303f95bb97aaab2964da5ba90ce31887a64491',sha256(proof.encode()).hexdigest()
# Only fix the single module-docstring warning in the accepted H1.
assert proof.count('/-! Finite graph certificates') == 1
proof=proof.replace('/-! Finite graph certificates','/- Finite graph certificates',1)
assert sha256(proof.encode()).hexdigest()=='cc324b8751778b6fdfdc5a49c823574f286c7fddd2fd0fa180906eb8e1e05f3d'
files=[('reductions/'+p+'.lean',parent),('reductions/'+rid+'.lean',red),('proofs/'+rid+'.H1.lean',proof)]
# New exact two-way splits keep every graph hypothesis; only the length interval changes.
for h,lo,hi,expected in [(3,17,18,'6fa7a6eea33f9d33bd9ec9d81421ab5bbb7115ae7847bd0fef0449176f631d56'),(4,19,20,'6a07390ccd450ddc0893eab67fdd8edfea110f146d1eee7fe0962a5448fd5ebb')]:
 child=rid+f'.H{h}.R1'; childns='OMA.R_'+child.replace('.','_')
 body=red.split(f'def H{h} : Prop :=\n',1)[1].split('\n\n',1)[0]
 cond=f'{lo} ≤ xs.length → xs.length ≤ {hi}'; assert body.count(cond)==1
 s=f'import OMAReductions.R_{rid.replace(".", "_")}\n\nnamespace {childns}\nopen SimpleGraph\n\n'
 for j,n in enumerate([lo,hi],1):
  s+=f'def H{j} : Prop :=\n'+body.replace(cond,f'xs.length = {n}')+'\n\n'
 s+=f'''theorem main : H1 → H2 → {ns}.H{h} := by
  intro first second X _ K _ a b bound apart atA atB floor exceptional separated near independent xs simple chain maximal lo hi
  by_cases eq : xs.length = {lo}
  · exact first X K a b bound apart atA atB floor exceptional separated near independent xs simple chain maximal eq
  · exact second X K a b bound apart atA atB floor exceptional separated near independent xs simple chain maximal (by omega)

end {childns}
'''
 assert sha256(s.encode()).hexdigest()==expected
 files.append(('reductions/'+child+'.lean',s))
for path,data in files:
 for base in [can,out]:
  dest=base/path;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data.encode())
 print(path,len(data.encode()),sha256(data.encode()).hexdigest())
