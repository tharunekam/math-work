"""Compose the actual subpacket numerals with the complete coloring-soundness theorem."""
from pathlib import Path
import re
d=Path(__file__).resolve().parent
out=['prelude','import FullChecker','import Init.TacticsExtra','namespace OMA.W315FirstRed','set_option maxHeartbeats 0','set_option maxRecDepth 100000']
for role in ['H1','H2','H3','H4']:
 inp=(d/(role+'Terminal.lean')).read_text();m=re.search(r'reject6 218 (\d+) 4 2 2 2 2 2 7 (\d+) (0x[0-9a-f]+) \((0x[0-9a-f]+), (0x[0-9a-f]+)\)',inp);assert m
 g,h,code,r,b=m.groups();n='fixed_coloring_'+role
 out.extend([f'theorem {n} : ClosedState 218 ({r}, {b}) :=',f'  reject6_sound (g := {g}) (r0 := 4) (r1 := 2) (r2 := 2) (r3 := 2) (r4 := 2) (r5 := 2) (r6 := 7)',f'    (height := {h}) (code := {code}) (by decide) (by decide +kernel)',f'#print axioms {n}',''])
out.append('end OMA.W315FirstRed');(d/'ConcreteColorings.lean').write_text('\n'.join(out)+'\n')
