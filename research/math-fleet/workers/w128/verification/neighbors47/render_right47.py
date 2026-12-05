"""Render the 121 right-extremizer cases and assemble the global 47 theorem."""
import argparse,gzip,json
from pathlib import Path
from render47 import header,ns,ptree
here=Path(__file__).resolve().parent
def emit(dest):
    rows=json.loads(gzip.decompress((here/'near47-cases.json.gz').read_bytes()))['width32_exact18_at_right']
    modules=[];dest.mkdir(parents=True,exist_ok=True)
    for start in range(0,len(rows),10):
        local=rows[start:start+10];name=f'DenseRight{start//10:03}';modules.append(name)
        parts=header({'NearPrefix'},name)
        for i,(m,t) in enumerate(local):
            parts.append(f'private def w{i} : OneWitness := ⟨{m},{ptree(t)}⟩')
            body=[f'private theorem p{i} : oneOK 32 26 58 29 w{i} = true := by',
                  f'  change Packing.check 58 29 _ (fixed 32 26 {m} true) (fixed 32 26 {m} false) = true']
            for v in [True,False]:
                offsets=ns(26+j for j in range(32) if bool(m>>j&1)==v)
                body.append(f'  rw [show fixed 32 26 {m} {str(v).lower()} = {offsets} from by decide +kernel]')
            body.append('  decide +kernel');parts.append('\n'.join(body))
        parts.append('def table : List OneWitness := '+ns(f'w{i}' for i in range(len(local))))
        parts.append('theorem good : table.all (oneOK 32 26 58 29) = true := by\n  simp only [table, List.all_cons, List.all_nil, '+', '.join(f'p{i}' for i in range(len(local)))+', Bool.and_true]')
        parts.append('end FourTermInterval.NeighborPacking.'+name)
        (dest/(name+'.lean')).write_text('\n\n'.join(parts)+'\n')
    name='NeighborRight29';parts=header(set(modules)|{'Classify32'},name)
    parts.append('def table : List OneWitness := '+' ++ '.join(m+'.table' for m in modules))
    parts.append('private theorem checked : table.all (oneOK 32 26 58 29) = true := by\n  simp only [table, List.all_append, '+', '.join(m+'.good' for m in modules)+', Bool.and_true]')
    parts.append('private theorem codes : table.map OneWitness.code = Extrema.maxima32 := by decide +kernel')
    parts.append('''theorem bound {s : Nat → Bool} (free : Free s 58) (full : 18 ≤ count s 26 32) :
    count s 0 58 ≤ 29 := by
  let t := fun j => s (26+j)
  have h : Free t 32 := free_translate free (by decide : 26+32≤58)
  have k : 18 ≤ count t 0 32 := by
    simpa only [t, count_translate, Nat.add_zero] using full
  have membership := Extrema.classify32 h k
  rw [← codes] at membership
  apply fromOne membership checked (by decide) free
  intro j hj
  simpa [t] using Extrema.mask_testBit t 0 32 j hj
#print axioms bound''')
    parts.append('end FourTermInterval.NeighborPacking.'+name)
    (dest/(name+'.lean')).write_text('\n\n'.join(parts)+'\n')
    (dest/'NeighborVerified47.lean').write_text('''import DenseAll
import NeighborRight29
import Neighbor47Reduction
import Classify26
import Neighbor48AfterClassification

namespace FourTermInterval.NeighborPacking

theorem upper90_le47 {s : Nat → Bool} (h : Free s 90) : count s 0 90 ≤ 47 :=
  global47 SmallBank.Certified26.upper26 AffineCover.Compact32.upperBound
    DenseAll.leftDense NeighborRight29.bound
    (fun free full => extreme26 Extrema.classify26 free false full) h

#print axioms upper90_le47
end FourTermInterval.NeighborPacking
''')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('output',type=Path);a=p.parse_args();emit(a.output)
