"""Generate full-mask checkFrom certificates with the normalized Fin 35 labels.

Every terminal decision is exactly the dead-side predicate of Classifier.lean.
Search heuristics choose split edges only; no quotient or geometry heuristic
ever closes a branch. The emitted Lean expression uses only Cert constructors.
"""
import argparse
from dataclasses import dataclass
from pathlib import Path
import json
import re

N = 35
LEAVES = (1 << 16) - 1
EXTRA = ((1 << 4) - 1) << 31
ACTIVE = LEAVES | EXTRA
LEFT = 255
RIGHT = 65280


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def trees(classifier):
    text = Path(classifier).read_text()
    snippet = text.split('private def treeEdgesList :', 1)[1].split('private lemma', 1)[0]
    edges = [(int(p), int(l)) for p, l in re.findall(r'\((\d+), (\d+)\)', snippet)]
    assert len(edges) == len(set(edges)) == 61
    return edges


def reach(frontier, adj):
    ans = 0
    for v in bits(frontier):
        ans |= adj[v]
    return ans


def forbidden(v, a, b):
    """Layers through distance seven, in the exact order used by distForb."""
    s1 = a[v]
    s2 = reach(s1, b) & ~(1 << v)
    s3 = reach(s2, a) & ~s1
    s4 = reach(s3, b) & ~(s2 | (1 << v))
    s5 = reach(s4, a) & ~(s1 | s3)
    s6 = reach(s5, b) & ~(s2 | s4 | (1 << v))
    s7 = reach(s6, a)
    return s1 | s3 | s5 | s7


def tail_lists(mask):
    yes, no = [], []
    for r in range(4):
        for c in range(4):
            (yes if mask & (1 << (4*r+c)) else no).append((r+31, c+31))
    return yes, no


@dataclass
class State:
    a: tuple
    f: tuple

    @classmethod
    def of(cls, tree, mask, fixed=()):
        adj = ([0]*35, [0]*35)
        forb = ([0]*35, [0]*35)
        yes, no = tail_lists(mask)
        for mats, edges in [(adj, tree+yes), (forb, no)]:
            for p,l in edges:
                mats[0][p] |= 1 << l
                mats[1][l] |= 1 << p
        for present,p,l in fixed:
            mats = adj if present else forb
            mats[0][p] |= 1 << l
            mats[1][l] |= 1 << p
        return cls(adj,forb)

    def branches(self,p,l):
        def extended(mats):
            ms = (mats[0].copy(), mats[1].copy())
            ms[0][p] |= 1 << l
            ms[1][l] |= 1 << p
            return ms
        return State(extended(self.a), self.f), State(self.a, extended(self.f))

    def inspect(self,side,v,room):
        a,b = self.a[side],self.a[1-side]
        existing = a[v]
        cand = ACTIVE & room & ~(self.f[side][v] | forbidden(v,a,b))
        cap = bool(cand & LEFT) + bool(cand & RIGHT) + min(3,(cand & EXTRA).bit_count())
        dv = min(existing.bit_count(),3)
        return dv+cap < 3, 3-dv, cand


def generate(s, side, selected, limit, stats, depth=0):
    stats['nodes'] += 1
    stats['depth'] = max(depth,stats['depth'])
    if stats['nodes'] > limit:
        raise ValueError(f"node limit reached: {limit}")
    room = sum(1 << i for i in bits(ACTIVE) if s.a[1-side][i].bit_count()<3)
    options = []
    for v in selected:
        dead, deficit, cand = s.inspect(side,v,room)
        if dead:
            return ['d',side,v]
        if not deficit:
            continue
        halfdomains = [cand & LEFT,cand & RIGHT]
        # Degree-one excess points/lines need both half-neighbors. If no
        # single half is forced, split the smallest complete candidate domain.
        forced = [half for half in halfdomains if half and
                  int(bool(cand & LEFT))+int(bool(cand & RIGHT))+
                  (cand & EXTRA).bit_count()==deficit]
        domain = min(forced, key=int.bit_count) if forced else cand
        options.append((domain.bit_count(), v, domain))
    if not options:
        raise ValueError('one-sided search failed to refute this attachment')
    _,v,domain = min(options)
    e = next(bits(domain))
    p,l = (v,e) if side==0 else (e,v)
    yes,no = s.branches(p,l)
    return ['s',p,l,generate(yes,side,selected,limit,stats,depth+1),
             generate(no,side,selected,limit,stats,depth+1)]


def render(cert):
    # Equal subtrees often occur hundreds of times beneath symmetric labels.
    # Local Lean let bindings retain the exact constructor tree after unfolding.
    order = {}
    def visit(node):
        key = tuple(node) if node[0]=='d' else (node[0],node[1],node[2],visit(node[3]),visit(node[4]))
        if key not in order:
            order[key] = len(order)
        return order[key]
    root = visit(cert)
    lines=[]
    for node,i in order.items():
        if node[0]=='d':
            rhs = '.dead' + ('Point' if node[1]==0 else 'Line') + ' ' + str(node[2])
        else:
            _,p,l,yes,no=node
            rhs=f'.split {p} {l} n{yes} n{no}'
        lines.append(f'let n{i} : Cert := {rhs}')
    lines.append(f'n{root}')
    return '\n  '.join(lines)


def lean_list(edges):
    return '['+', '.join(f'({p}, {l})' for p,l in edges)+']'


def main():
    arg=argparse.ArgumentParser()
    arg.add_argument('--mask',type=int,required=True)
    arg.add_argument('--classifier',type=Path,default=Path(__file__).resolve().parent.parent/'checker/Classifier.lean')
    arg.add_argument('--side',type=int,default=0,choices=[0,1])
    arg.add_argument('--choose',type=int,nargs='+',default=[31,32,33,34])
    arg.add_argument('--limit',type=int,default=1000000)
    arg.add_argument('--out',type=Path,required=True)
    args=arg.parse_args()
    stats={'nodes':0,'depth':0}
    initial=State.of(trees(args.classifier),args.mask)
    cert=generate(initial,args.side,args.choose,args.limit,stats)
    yes,no=tail_lists(args.mask)
    name=f'mask{args.mask}'
    source='import Classifier\n\nnamespace Cage70.Checker\n\n'+f'def {name} : Cert :=\n  '+render(cert)+'\n\n'
    source+=f'def {name}Edges : List (ℕ × ℕ) := '+lean_list(yes)+'\n'
    source+=f'def {name}Absent : List (ℕ × ℕ) := '+lean_list(no)+'\n\n'
    source+='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
    source+=f'theorem {name}_checked (b c : Models) :\n    checkFrom b c {name} {name}Edges {name}Absent = true := by\n  rfl\n\nend Cage70.Checker\n'
    args.out.write_text(source)
    print(json.dumps({'mask':args.mask,'side':args.side,'chosen':args.choose,**stats,'source_bytes':len(source.encode())}))

if __name__=='__main__':
    main()
