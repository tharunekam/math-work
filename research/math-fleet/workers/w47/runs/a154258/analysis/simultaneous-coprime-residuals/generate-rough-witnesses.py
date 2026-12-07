"""Certify an eligible residual prime at least 53 for every input from 55 to 1157."""
import argparse
import importlib.util
from pathlib import Path


def emit(out):
    src = Path(__file__).with_name('generate-least-factor-witnesses.py')
    module = importlib.util.spec_from_file_location('least_witnesses',src)
    common = importlib.util.module_from_spec(module)
    module.loader.exec_module(common)
    rows = common.classify()
    groups=[]
    for lower in range(55,1158,48):
        upper=min(lower+48,1158)
        name=f'RoughWitness{lower}'
        groups.append((name,lower,upper))
        entries=[]
        for n in range(lower,upper):
            q,h,s,t = next(item for item in rows[n] if item[0]>=53 and item[0]==n-item[1])
            entries.append(f'({h},{s},{t})')
        body=f'''module

prelude
public import CoreRoughFinite
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace A154258.ResidueCertificate.Core.{name}
private def data : Array CandidateStamp := #[{','.join(entries)}]
private def stamp (u : Fin {upper-lower}) := data[u.val]!
private theorem facts : ∀ u : Fin {upper-lower}, RoughStamp ({lower}+u.val) 142132 (stamp u) := by decide +kernel
theorem covered (n : Nat) (lo : {lower} ≤ n) (hi : n < {upper}) : HasRough53 n 142132 := by
  let u : Fin {upper-lower} := ⟨n-{lower},by omega⟩
  have eq : {lower}+u.val=n := by dsimp [u]; omega
  obtain ⟨h,good,rough,_⟩ := rough_of_stamp (show {lower}+u.val<35*35 by omega) (stamp u) (facts u)
  exact eq ▸ (show HasRough53 ({lower}+u.val) 142132 from ⟨h,good,rough⟩)
#print axioms covered
end A154258.ResidueCertificate.Core.{name}
'''
        (out/(name+'.lean')).write_text(body)
    body='module\n\nprelude\n'+''.join('public import '+name+'\n' for name,_,_ in groups)
    body+='''import Init.RCases
@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core
theorem rough_from_55
    (tail : ∀ n, 1158 ≤ n → AvoidsWithin 14 n 142132)
    (n : Nat) (lo : 55 ≤ n) : HasRough53 n 142132 := by
'''
    for name,lower,upper in groups:
        body+=f'  rcases Classical.em (n < {upper}) with h{lower} | h{lower}\n  · exact {name}.covered n (by omega) h{lower}\n'
    body+='''  exact rough_residual (tail n (by omega))
#print axioms rough_from_55
end A154258.ResidueCertificate.Core
'''
    (out/'RoughWitnessCutoff.lean').write_text(body)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    emit(args.output)
