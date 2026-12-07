import json
from pathlib import Path
base=Path(__file__).resolve().parent
out=base.parent/'square-core/src/FleetHelpers'
cells=json.loads((base/'cells.json').read_text())
def linear(co):
 terms=['('+str(z)+')*'+x if z not in (0,1,-1) else (x if z==1 else '(-'+x+')') for z,x in zip(co,['t','a','b','c','d']) if z]
 return '('+'+'.join(terms)+')' if terms else '(0:Int)'
def vec(coords):return '⟨'+','.join(map(str,coords))+'⟩'
def emit(c):
 i=c['id'];tag=f'{i:02}';rays=list(map(vec,c['rays']));rlist='['+','.join(rays)+']';low=str(c['low']).lower()
 h=f'prelude\nimport FleetHelpers.SquareCell\n\nnamespace FleetHelpers.SquarePolar\nset_option maxRecDepth 6000\nset_option maxHeartbeats 6000000\n'
 h+=f'\nprivate theorem rays{tag} : checkRays 6 {low} {rlist} = true := by decide +kernel\n'
 f=list(map(linear,c['coordinates']))
 h+=f'\ntheorem cell{tag} (t a b c d : Int)\n    '+' '.join(f'(h{j} : 0 ≤ {v})' for j,v in enumerate(f))+' :\n    0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩ := by\n'
 h+='  apply '+('withLow' if c['low'] else 'withHigh')+'\n  · change '+('a+b+c+d ≤ t' if c['low'] else 't ≤ a+b+c+d')+'\n    omega\n'
 h+='  · apply unscale\n    apply checks _ _ _ rays'+tag+'\n'
 args=[f'({v} : Vec)' for v in rays]
 h+='    have combo := coneFive '+' '.join(args+f+[f'h{j}' for j in range(5)])+'\n'
 h+='    have eq : sumFive '+' '.join(f'(scale {v} {r})' for v,r in zip(f,args))+' = scale 2 ⟨t,a,b,c,d⟩ := by\n'
 h+='      unfold sumFive scale plus\n      congr 1 <;> dsimp only <;> omega\n    exact eq ▸ combo\n\n#print axioms cell'+tag+'\nend FleetHelpers.SquarePolar\n'
 (out/f'SquareChart{tag}.lean').write_text(h)
for c in cells['cells']:emit(c)
def tree(node,depth=0):
 pad='  '*depth
 if isinstance(node,int):return pad+f'apply cell{node:02} <;> omega\n'
 pred=linear(node['hyperplane']);l=tree(node['left'],depth+1);r=tree(node['right'],depth+1)
 def dotblock(s):return pad+'· '+s.lstrip()
 return pad+'by_cases h'+str(depth)+' : '+pred+' ≤ 0\n'+dotblock(l)+dotblock(r)
upper='prelude\n'+''.join('import FleetHelpers.SquareChart%02d\n'%x['id'] for x in cells['cells'])+'\nnamespace FleetHelpers.SquarePolar\nset_option maxHeartbeats 6000000\n\ntheorem bounded (t a b c d : Int) (ta : 0≤a) (tb : 0≤b) (tc : 0≤c) (td : 0≤d) (ua : a≤t) (ub : b≤t) (uc : c≤t) (ud : d≤t) :\n    0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩ := by\n'+tree(cells['tree'],1)+'\n#print axioms bounded\nend FleetHelpers.SquarePolar\n'
(out/'SquareBlockBound.lean').write_text(upper)
pref='prelude\nimport FleetHelpers.SquareCell\n\nnamespace FleetHelpers.SquarePolar\nset_option maxHeartbeats 6000000\n'
lines=[pref+'\ntheorem cover']
for c in cells['cells']:
 i=c['id'];x=list(map(linear,c['coordinates']))
 lines.append(f'    (case{i:02} : ∀ t a b c d : Int, '+''.join(f'0 ≤ {v} → ' for v in x)+'0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)')
lines.append('    (t a b c d : Int) (ta : 0≤a) (tb : 0≤b) (tc : 0≤c) (td : 0≤d) (ua : a≤t) (ub : b≤t) (uc : c≤t) (ud : d≤t) :\n    0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩ := by')
lines.append(tree(cells['tree'],1).replace('apply cell','apply case'))
lines.append('#print axioms cover\nend FleetHelpers.SquarePolar\n')
(out/'SquareCoverage.lean').write_text('\n'.join(lines))
upper=upper.replace('prelude\n','prelude\nimport FleetHelpers.SquareCoverage\n')
pos=upper.index(' := by\n');rest=upper.index('\n#print axioms bounded',pos)
upper=upper[:pos]+' :=\n  cover '+ ' '.join(f'cell{r["id"]:02}' for r in cells['cells'])+' t a b c d ta tb tc td ua ub uc ud\n'+upper[rest:]
(out/'SquareBlockBound.lean').write_text(upper)
