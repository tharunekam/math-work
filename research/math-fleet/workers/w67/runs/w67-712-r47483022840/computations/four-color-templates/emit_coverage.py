"""Generate the finite four-color model index and importable Lean coverage proofs."""
import itertools,json,gzip,collections
from pathlib import Path
from emit_cone import model,words

def syntax(xs):return '['+','.join(map(str,xs))+']'

def common():
    ix={w:1<<i for i,w in enumerate(words)}
    forbidden=[]
    for q in itertools.combinations_with_replacement(range(4),4):
        faces=[ix.get(q[:i]+q[i+1:]) for i in range(4)]
        if all(faces):forbidden.append(sum(set(faces)))
    pre='''import FleetHelpers.FourColorMonotone

namespace FleetHelpers.FourColorCoverage
open FleetHelpers.FourColorScore

/-- Each mask lists the distinct colored triple faces of a four-color multiset.
Profiles with a monochromatic triple already have an absent face. -/
def forbidden : List Nat := '''
    return pre+syntax(sorted(set(forbidden)))+'''

def legal (m : Nat) : Bool :=
  decide (m < 65536) && forbidden.all (fun f => decide ((m &&& f) ≠ f))

def validAt (lo : Nat) (maxima : List Nat) (entry : Nat × Nat) : Bool :=
  let m := lo+entry.2
  if legal m then decide ((m &&& entry.1) = m ∧ entry.1 ∈ maxima) else true

def covers (lo : Nat) (choices maxima : List Nat) : Bool :=
  choices.zipIdx.all (validAt lo maxima)

theorem from_block {lo m : Nat} {choices maxima : List Nat}
    (covered : covers lo choices maxima = true) (known : ∀ t ∈ maxima, SortedBound t)
    (low : lo ≤ m) (high : m < lo+choices.length) (safe : legal m = true) : SortedBound m := by
  let i := m-lo
  have hi : i < choices.length := by dsimp [i]; omega
  have name : lo+i = m := by dsimp [i]; omega
  let v := choices[i]
  have pos : (v,i) ∈ choices.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [v,hi])
  have hv := List.all_eq_true.mp covered (v,i) pos
  have pair : (m &&& v) = m ∧ v ∈ maxima := by simpa [validAt,name,safe] using hv
  exact subset_bound pair.1 (known v pair.2)

end FleetHelpers.FourColorCoverage
'''

def module4(root,packet):
    rows=json.loads(gzip.decompress(Path(packet).read_bytes()))['rows']
    ids={model(a,b):i for i,(a,b,t) in enumerate(rows)}
    # Construct the whole downward closure under deletion of licensed words.
    # Store any one containing certified case for each valid model.
    maxima={};pending=[(m,m) for m in ids]
    while pending:
        m,top=pending.pop()
        if m in maxima:continue
        maxima[m]=top
        pending.extend((m^(1<<i),top) for i in range(16) if m>>i&1)
    assert len(ids)==1218 and len(maxima)==5689
    root=Path(root);root.mkdir(parents=True,exist_ok=True)
    (root/'FourColorCoverage.lean').write_text(common())
    for i in range(256):
        lo=256*i;slice_=[maxima.get(j,0) for j in range(lo,lo+256)]
        known=sorted({maxima[j] for j in range(lo,lo+256) if j in maxima})
        name=f'FourColorInterval{i:03d}'
        lines=['import FleetHelpers.FourColorCoverage']+[f'import FleetHelpers.FourColorCase{ids[j]:04d}' for j in known]
        lines+=['','namespace FleetHelpers.'+name,'open FleetHelpers.FourColorScore FleetHelpers.FourColorCoverage','',
                'def choices : List Nat := '+syntax(slice_),'def maxima : List Nat := '+syntax(known),'',
                f'theorem checked : covers {lo} choices maxima = true := by decide +kernel','',
                'theorem known : ∀ t ∈ maxima, SortedBound t := by','  intro t ht']
        if known:
            lines+=['  simp only [maxima,List.mem_cons,List.not_mem_nil,or_false] at ht',
                    '  rcases ht with '+' | '.join('rfl' for _ in known)]
            lines += [('  · ' if len(known)>1 else '  ')+'exact FourColorCase'+str(ids[j]).zfill(4)+'.bound' for j in known]
        else:lines+=['  simp [maxima] at ht']
        lines+=['',f'theorem bound (m : Nat) (low : {lo} ≤ m) (high : m < {lo+256}) (safe : legal m = true) : SortedBound m :=',
                '  from_block checked known low (by exact high) safe','',f'end FleetHelpers.{name}','']
        (root/(name+'.lean')).write_text('\n'.join(lines))
    def join(a,b):
        if b==a+1:return f'FourColorInterval{a:03d}'
        mid=(a+b)//2;left=join(a,mid);right=join(mid,b);name=f'FourColorRange{a:03d}To{b:03d}'
        lines=[f'import FleetHelpers.{left}',f'import FleetHelpers.{right}','','namespace FleetHelpers.'+name,
               'open FleetHelpers.FourColorScore FleetHelpers.FourColorCoverage','',
               f'theorem bound (m : Nat) (low : {256*a} ≤ m) (high : m < {256*b}) (safe : legal m = true) : SortedBound m := by',
               f'  by_cases h : m < {256*mid}',f'  · exact {left}.bound m low h safe',
               f'  · exact {right}.bound m (by omega) high safe','',f'end FleetHelpers.{name}','']
        (root/(name+'.lean')).write_text('\n'.join(lines));return name
    whole=join(0,256)
    final=f'''import FleetHelpers.{whole}

namespace FleetHelpers.FourColorTheorem
open FleetHelpers.FourColorScore FleetHelpers.FourColorCoverage

theorem upper (m : Nat) (h : legal m = true) : SortedBound m := by
  exact {whole}.bound m (Nat.zero_le _) (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1) h

theorem attained : legal 593 = true ∧ score 593 (1/3) (1/3) (1/3) 0 = 5/9 := by
  constructor
  · decide +kernel
  · unfold score
'''
    for i in range(16):final+=f'    have e{i} : coefficient 593 {i} = {int(bool(593>>i&1))} := by rfl\n'
    final+='    norm_num ['+','.join(f'e{i}' for i in range(16))+']\n\nend FleetHelpers.FourColorTheorem\n'
    (root/'FourColorTheorem.lean').write_text(final)

if __name__=='__main__':
    import sys
    module4(sys.argv[1],sys.argv[2])
