import json
import re
from itertools import combinations
from pathlib import Path

here = Path(__file__).resolve().parent
edges = list(combinations(range(7), 2))
goals = []
for v in combinations(range(7), 3):
    bits = [edges.index(e) for e in combinations(v, 2)]
    goals.append((sum(1<<i for i in bits), 0, 'frozen', v, bits))
for v in combinations(range(7), 4):
    bits = [edges.index(e) for e in combinations(v, 2)]
    for skip in range(6):
        take = bits[:skip] + bits[skip+1:]
        goals.append((0,sum(1<<i for i in take),'diamond%d'%skip,v,take))

prefix = '''prelude
import Init.Prelude

namespace Erdos132.RamseySeven

def below : Nat → Nat → Bool
  | .zero, .zero => false
  | .zero, .succ _ => true
  | .succ _, .zero => false
  | .succ a, .succ b => below a b

inductive Witness (g : Nat → Nat → Bool) : Prop where
  | frozen (a b c : Nat) (ab : Eq (below a b) true) (bc : Eq (below b c) true)
      (bound : Eq (below c 7) true) (h1 : Eq (g a b) false)
      (h2 : Eq (g a c) false) (h3 : Eq (g b c) false) : Witness g
'''
for k in range(6):
    prefix += '  | diamond%d (a b c d : Nat) (ab : Eq (below a b) true)\n' % k
    prefix += '      (bc : Eq (below b c) true) (cd : Eq (below c d) true) (bound : Eq (below d 7) true)\n'
    pairs = ['a b','a c','a d','b c','b d','c d']
    prefix += '      ' + ' '.join('(h%d : Eq (g %s) true)' % (i,e) for i,e in enumerate(pairs) if i!=k)
    prefix += ' : Witness g\n'
prefix += '''
theorem splitBit {P : Prop} : (b : Bool) → (Eq b false → P) → (Eq b true → P) → P
  | false, lo, _ => lo rfl
  | true, _, hi => hi rfl

end Erdos132.RamseySeven
'''
(here / 'RamseySevenBase.lean').write_text(prefix)
pages = []
counts = {'internal':0,'leaves':0,'maximum_depth':0}

def binder(edge, term):
    name = 'h%d' % edge
    return name if re.search(r'\b%s\b' % name, term) else '_'


def branch(false, true, hypotheses, depth, cut=True):
    scores = [0] * len(edges)
    for f,t,name,vertices,indices in goals:
        if f & true or t & false:
            continue
        missing = (f|t) & ~(true|false)
        if not missing:
            counts['maximum_depth'] = max(counts['maximum_depth'],depth)
            counts['leaves'] += 1
            args = [*map(str,vertices), *(['rfl']*len(vertices)), *['h%d'%i for i in indices]]
            return '(Witness.%s %s)' % (name, ' '.join(args))
        for i in range(len(edges)):
            if missing & (1<<i):
                scores[i] += 32 >> missing.bit_count()
    assert max(scores), 'obstruction-free completion'
    if depth == 5 and cut:
        name = 'page%02d'%len(pages)
        module = 'RamseySevenPage%02d'%len(pages)
        proof = branch(false,true,hypotheses,depth,False)
        args = ' '.join('(%s : Eq (g %d %d) %s)' % (binder(i, proof), *edges[i], value)
                        for i, value in hypotheses)
        text = 'prelude\nimport RamseySevenBase\n\nnamespace Erdos132.RamseySeven\n'
        text += 'set_option maxRecDepth 8192\nset_option maxHeartbeats 5000000\n'
        text += 'theorem %s (g : Nat → Nat → Bool) %s : Witness g :=\n  %s\n' % (name,args,proof)
        text += '#print axioms %s\nend Erdos132.RamseySeven\n' % name
        (here/(module+'.lean')).write_text(text)
        pages.append(module)
        return '(%s g %s)' % (name,' '.join('h%d'%i for i,_ in hypotheses))
    counts['internal'] += 1
    i = scores.index(max(scores))
    lo = branch(false | (1<<i), true, hypotheses+[(i,'false')], depth+1)
    hi = branch(false, true | (1<<i), hypotheses+[(i,'true')], depth+1)
    pad = '  ' * (depth+2)
    return '(splitBit (g %d %d) (fun %s =>\n%s%s) (fun %s =>\n%s%s))' % (
        *edges[i], binder(i, lo), pad, lo, binder(i, hi), pad, hi)

term = branch(0,0,[],0)
source = 'prelude\n'+''.join('import %s\n'%p for p in pages)
source += '\nnamespace Erdos132.RamseySeven\nset_option maxRecDepth 8192\n'
source += 'theorem frozen_or_diamond (g : Nat → Nat → Bool) : Witness g :=\n  '+term
source += '\n\n#print axioms frozen_or_diamond\nend Erdos132.RamseySeven\n'
(here/'RamseySeven.lean').write_text(source)
assert counts == {'internal':2218,'leaves':2219,'maximum_depth':19}, counts
assert len(pages) == 30
print(json.dumps(counts))
