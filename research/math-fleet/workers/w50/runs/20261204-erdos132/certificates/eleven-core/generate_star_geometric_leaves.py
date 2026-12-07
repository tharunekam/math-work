"""Generate checked geometric uses of the 2,872 witnesses of the 5523 star certificate."""
import argparse
import json
from pathlib import Path
from itertools import combinations

NS = 'Erdos132.StarRoot5523.Physical'
COMMON = (
    'namespace ' + NS + '\n'
    'open Erdos132.PatternRestriction Erdos132.StarTrie Erdos132.StarRuleGeometry\n'
    'open Erdos132.PhysicalStarRules Erdos132.Coverage Erdos132.Coverage.Catalogue\n'
    'set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n')
END = '\nend ' + NS + '\n'
GROUP = 24


def digits(values, base):
    return sum(v * base**i for i, v in enumerate(values))


def build(packet, output):
    output.mkdir(parents=True, exist_ok=True)
    nine = digits(map(int, packet['word']), 4)
    shared = '''import PhysicalStarRules
import StarRoot5523Rules
import AllActualExclusions
import AllSixRootObstructions
''' + COMMON + f'''
def base : Base := fun i j => ({nine} / 4^(edgePos 9 i j)) % 4

def site (m code : Nat) (i : Fin m) : Fin 10 :=
  ⟨code / 10^i.val % 10, Nat.mod_lt _ (by decide)⟩

def palette (code : Nat) (i : Fin 4) : Fin 5 :=
  ⟨code / 5^i.val % 5, Nat.mod_lt _ (by decide)⟩

def Closed (r : Rule) : Prop :=
  ∀ (g : Colouring 10 5) (f : Nat → Nat), (∀ l ∈ r, f l.1 = l.2) →
    Agrees g base 9 f → ¬ Realizable g

def closedAt (i : Nat) : Prop := Closed (rules[i]?.getD [])

theorem forbidden (r : Rule) (m : Nat) (small : Colouring m 4) (v u : Nat)
    (vi : Function.Injective (site m v)) (ui : Function.Injective (palette u))
    (check : fits base 9 r (fun a b => (small a b).val) (fun a => (site m v a).val)
      (recode ⟨palette u,ui⟩)) (no : ¬ Realizable small) : Closed r := by
  intro g f h ext
  exact reject_forbidden small g base 9 r f h ext ⟨site m v,vi⟩ ⟨palette u,ui⟩ check no

theorem circle (r : Rule) (v p q : Nat) (vi : Function.Injective (site 5 v))
    (check : circles base 9 r (fun a => (site 5 v a).val) p q) : Closed r := by
  intro g f h ext
  exact reject_circles g base 9 r f h ext ⟨site 5 v,vi⟩ p q check
''' + END
    (output/'StarPhysicalCommon.lean').write_text(shared)
    models = sorted({r['witness']['id'] for r in packet['rules'] if r['witness']['kind']=='forbidden'})
    excluded = ['import StarPhysicalCommon\n', COMMON]
    for i in models:
        n = 4 if i < 22 else (5 if i < 524 else 6)
        excluded.append(f'theorem bad{i} : ¬ Realizable (packed {n} (codes ({i} : Id))) := by\n')
        if n == 6:
            excluded.append(f'  exact SixForbidden.all_impossible ({i} : Id) (by decide) (by decide)\n')
        else:
            excluded.append(f'  have sz : sites ({i} : Id) = {n} := by decide +kernel\n'
                            f'  simpa only [sz] using AlgebraicCatalogue.excluded_unrealizable ({i} : Id) (by decide +kernel)\n')
    (output/'StarPhysicalModels.lean').write_text(''.join(excluded)+END)
    root = {p:int(c) for p,c in zip(combinations(range(9),2),packet['word'])}
    pages = []
    checked = '(by unfold Function.Injective; decide +kernel)'
    fit = '(by unfold fits; decide +kernel)'
    circ = '(by unfold circles; decide +kernel)'
    for start in range(0,len(packet['rules']),GROUP):
        rows = packet['rules'][start:start+GROUP]
        page = start//GROUP
        name = f'StarPhysicalPage{page}'
        parts = ['import StarPhysicalModels\n', COMMON]
        for off, row in enumerate(rows):
            i = start+off
            data = row['witness']
            parts.append(f'theorem row{i} : closedAt {i} := by\n  unfold closedAt\n')
            if data['kind']=='forbidden':
                model = data['id']
                v = digits(data['site'],10)
                u = digits(data['colour'],5)
                n = len(data['site'])
                parts.append(f'  exact forbidden _ {n} (packed {n} (codes ({model} : Id))) {v} {u} {checked} {checked} {fit} bad{model}\n')
            else:
                a,b = data['poles']
                x,*_ = data['common']
                edges = root | {(j,9):c for j,c in zip(row['indices'],row['labels'])}
                p,q = (edges[tuple(sorted((z,x)))] for z in (a,b))
                v = digits(data['poles']+data['common'],10)
                parts.append(f'  exact circle _ {v} {p} {q} {checked} {circ}\n')
        stop=start+len(rows)
        def choose(lo,hi,level):
            pad='  '*level
            if hi-lo==1:
                return f'{pad}have eq : i = {lo} := by omega\n{pad}simpa only [eq] using row{lo}\n'
            mid=(lo+hi)//2
            return f'{pad}by_cases h{mid} : i < {mid}\n{pad}·\n'+choose(lo,mid,level+1)+f'{pad}·\n'+choose(mid,hi,level+1)
        parts.append(f'theorem page{page} (i : Nat) (lo : {start} ≤ i) (hi : i < {stop}) : closedAt i := by\n'+choose(start,stop,1))
        (output/(name+'.lean')).write_text(''.join(parts)+END+f'#print axioms {NS}.page{page}\n')
        pages.append((name,start,stop))
    final = ['import StarRoot5523\n']+[f'import {name}\n' for name,_,_ in pages]+[COMMON]
    def resolve(lo,hi,level):
        pad='  '*level
        if hi-lo==1:
            return f'{pad}exact page{lo} i (by omega) (by omega)\n'
        mid=(lo+hi)//2
        split=pages[mid][1]
        return f'{pad}by_cases h{mid} : i < {split}\n{pad}·\n'+resolve(lo,mid,level+1)+f'{pad}·\n'+resolve(mid,hi,level+1)
    final.append(f'theorem all_closed (i : Nat) (hi : i < {len(packet["rules"])}) : closedAt i := by\n'+resolve(0,len(pages),1))
    final.append(f'''
/-- Every completion of the nine fixed sites with a fifth distance fails
to be realizable on ten distinct planar sites. -/
theorem no_extension (g : Colouring 10 5) (f : Nat → Nat) (range : ∀ i, f i < 5)
    (ext : Agrees g base 9 f) : ¬ Realizable g := by
  obtain ⟨i,r,found,agree⟩ := Erdos132.StarRoot5523.covers f range
  have present : i < rules.size := by
    by_contra absent
    rw [getElem?_neg rules i absent] at found
    contradiction
  have len : rules.size = {len(packet['rules'])} := by decide +kernel
  have h := all_closed i (by simpa only [len] using present)
  unfold closedAt at h
  rw [found] at h
  exact h g f agree ext
'''+END+f'#print axioms {NS}.no_extension\n')
    (output/'StarPhysicalComplete.lean').write_text(''.join(final))
    return len(models), len(pages)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificate',type=Path)
    p.add_argument('out',type=Path)
    args=p.parse_args()
    models, pages=build(json.loads(args.certificate.read_text()),args.out)
    print(f'{models} distinct forbidden models, {pages} pages')
