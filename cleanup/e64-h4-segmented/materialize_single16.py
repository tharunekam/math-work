from pathlib import Path
from hashlib import sha256
import sys,gzip,re
r=Path(sys.argv[1]); a=Path(sys.argv[2]);out=Path(sys.argv[3])
raw=(r/'DirectP16.lean').read_bytes()
assert sha256(raw).hexdigest()=='f3c79cd4d80e3c57fa7420928f08d4261f5001fe45d0ee6ff137d0ef837aa373'
s=raw.decode();patch=(a/'FanBridge.leanpart').read_text(encoding='utf8')
i=s.index('def routeHits (neighbors : Nat → List Nat)');j=s.index('def sweepHinted (neighbors : Nat → List Nat)',i)
s=s[:i]+patch+s[j:]
ns='W402.LongestPath.Fixed.BlockPlanData';begin='namespace '+ns+'\n';end='end '+ns
start=s.index(begin+'private def routePage16');stop=s.index(end,start)+len(end)+1
part=gzip.decompress((a/'Fan16.gz').read_bytes());assert sha256(part).hexdigest()=='6824d2785c468137b51bd535f3837bc93505fd9c25b900b764414a53a7c21950'
dec=(a/'FanDecoder.leanpart').read_text(encoding='utf8');assert sha256(dec.encode()).hexdigest()=='1c50952281ece6ef09ac78672610fa1662a6e6ce081837c62b50a5ec38f8232e'
s=s[:start]+dec+'\n'+part.decode()+s[stop:]
assert sha256(s.encode()).hexdigest()=='e7d2dd5829b7c66e3ce1c1ced332e34498302e2b944fca77955c5e43cb226db1',sha256(s.encode()).hexdigest()
(r/'FanP16.lean').write_bytes(s.encode())
root='Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R2';rid=root+'.H4.R1'
s=re.sub(r'^#print axioms .*\n','',s,flags=re.M).rstrip()+'\n\n'
s=s.replace('import OMAReductions.R_'+root.replace('.','_')+'\n','import OMAReductions.R_'+rid.replace('.','_')+'\n',1)
s=s.replace('/-! Finite graph certificates','/- Finite graph certificates',1)
s+='''open SimpleGraph W402.LongestPath W402.LongestPath.Fixed

open W402.LongestPath.Fixed.BlockPlanData

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1.H2 := by
  intro X _ K _ a b bound _ _ _ floor exceptional separated near independent xs simple chain maximal eq
  classical
  by_contra absent
  let rules : Restrictions K a b := {
    cap := bound
    floor := floor
    exceptions := exceptional
    separated := separated
    near := near
    independent := independent
    free := fun e lower cycle => absent ⟨e,lower,cycle⟩
  }
  have longest : Longest K.Adj xs := ⟨simple,chain,maximal⟩
  obtain ⟨placed⟩ := real_pathDiagram (fun v => K.degree v) (fun h => h.symm) longest
  have maxN : ∀ ys : List X, ys.Nodup → ys.IsChain K.Adj → ys.length ≤ 16 := by
    simpa only [eq] using maximal
  have realN : Nonempty (((PackedBoard.pack (pathDiagram 16)).diagram).Real K.Adj (fun v => K.degree v)) := by
    rw [← eq]
    exact PackedBoard.real_pack (simple.length_le_card.trans bound) placed
  exact segmented_order16 K rules maxN realN
'''
assert sha256(s.encode()).hexdigest()=='30718039714478046afc900d5d34630ff8a4003b1bfc4bbdca65874fd565df3c',sha256(s.encode()).hexdigest()
out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(s.encode());print(out,len(s.encode()),sha256(s.encode()).hexdigest())
