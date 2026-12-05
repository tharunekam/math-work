from fractions import Fraction as F
from pathlib import Path
from math import lcm
import json,sys
spec=json.loads(Path(sys.argv[1]).read_text())
dest=Path(sys.argv[2]); dest.mkdir(exist_ok=True,parents=True)
core="""prelude
import Init.Omega

namespace MO515077.FourierSchedule

def gain (den a v w : Int) : Int :=
  max 0 (min (2567*(a*v)-2000*(den*w)) (1000*(den*w)-433*(a*v)))

theorem fromLeft (den a v w : Int) (h : a*v ≤ den*w) :
    2567*(a*v)-2000*(den*w) ≤ gain den a v w := by
  unfold gain
  omega

theorem fromRight (den a v w : Int) (h : den*w ≤ a*v) :
    1000*(den*w)-433*(a*v) ≤ gain den a v w := by
  unfold gain
  omega

theorem nonneg (den a v w : Int) : 0 ≤ gain den a v w := by
  unfold gain
  omega

end MO515077.FourierSchedule
"""
(dest/'FourierScheduleCore.lean').write_text(core)
modules=['FourierScheduleCore']
metadata=[]
def addle(items):
    if len(items)==1:return items[0]
    return 'Int.add_le_add ('+addle(items[:-1])+') ('+items[-1]+')'
for target,case in enumerate(spec,1):
    scales=list(map(F,case['finite_scales']))
    knots=[F(x[0]) for x in case['knots']]
    group=[]
    for i,(left,right) in enumerate(zip(knots,knots[1:])):
        mid=(left+right)/2
        active=[x for x in scales if F(2000,2567)<x*mid<F(1000,433)]
        den=lcm(10,*(v.denominator for v in active))
        target_coeff=(target*1000*den+9*den//10)
        terms=[]; low=[]; step=[]
        for j,v in enumerate(active):
            a=int(v*den); L=v*mid<1
            terms.append(f'gain {den} {a} v w')
            low.append(f'(2567*({a}*v)-2000*({den}*w))' if L else f'(1000*({den}*w)-433*({a}*v))')
            side='fromLeft' if L else 'fromRight'
            step.append(f'{side} {den} {a} v w (by omega)')
        name=f'bound_{target}_{i:02d}'
        src=f'theorem {name} (v w : Int) (hw : 0 < w)\n    (ha : {left.numerator}*w ≤ {left.denominator}*v) (hb : {right.denominator}*v ≤ {right.numerator}*w) :\n    {target_coeff}*w ≤ '+ ' + '.join(terms)+' := by\n  calc\n    _ ≤ '+' + '.join(low)+' := by omega\n    _ ≤ _ := '+addle(step)+'\n\n#print axioms '+name+'\n'
        group.append(src)
        metadata.append([name,str(left),str(right),[str(v) for v in active]])
        if len(group)==4 or i==len(knots)-2:
            module=f'FourierSchedule{target}Part{i//4:02d}'
            (dest/(module+'.lean')).write_text('prelude\nimport FourierScheduleCore\n\nnamespace MO515077.FourierSchedule\n\n'+'\n'.join(group)+'\nend MO515077.FourierSchedule\n')
            modules.append(module);group=[]
(dest/'order.json').write_text(json.dumps(modules))
(dest/'ranges.json').write_text(json.dumps(metadata))
