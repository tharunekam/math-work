"""Emit a numerical and geometric proof with a packed schedule of selected canonical pages."""
import argparse
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--fast',action='store_true',help='Use the checked finite inverse to skip per-literal forward-table tests')
    parser.add_argument('--subcase',type=Path,help='Metadata for a derived subtree whose cases are assembled by Boolean elimination')
    args=parser.parse_args()
    order=json.loads(args.order.read_bytes())
    data=json.loads((HERE/'manifest.json').read_bytes())
    node=order['node']; group=order['group']
    if args.subcase:
        entry=json.loads(args.subcase.read_bytes())
        parent=next(c for c in data['cases'] if c['node']==entry['parent'])
        assert entry['node']==node and parent['group']==entry['group'] and parent['canonical_case']==entry['canonical_case']
    else:
        entry=next(c for c in data['cases'] if c['node']==node)
    assert order['tree_sha256']==entry['tree_sha256'] and group==entry['group']
    first, second = [(True,True),(True,False),(False,True),(False,False)][entry['canonical_case']-1]
    canonical=f'{str(first).lower()} {str(second).lower()} {group} cube'
    cube='['+','.join(f'({abs(x)-1},{str(x>0).lower()})' for x in entry['prefix_units'])+']'
    if args.subcase:
        import sys
        sys.path.insert(0,str(HERE.parent/'pruned'))
        from numerals import emit,pack
        tree=args.subcase.parent/'stage6.tree'
        from hashlib import sha256
        assert sha256(tree.read_bytes()).hexdigest()==entry['tree_sha256']
        words,_,fuel=pack(list(map(int,tree.read_text().split())),11)
        assert fuel==entry['fuel']
        tape=emit(node,words)
    else:
        tape='\n'.join(line for line in (HERE/'LeafTapes.lean').read_text().splitlines()
                       if line.startswith(f'private def {node}p') or line.startswith(f'def {node} :'))
    assert f'def {node} : Tape' in tape
    width=(order['available_pages']-1).bit_length()
    order_value=min((order[mode] for mode in ['greedy','productive_sweeps','trimmed'] if mode in order),key=lambda a:a['clause_visits'])
    schedule=order_value['pages']
    codes=sum(i << (width*j) for j,i in enumerate(schedule))
    page_defs=[]
    for i in sorted(set(schedule)):
        page_defs.append(f'''private def page{i} :
    {{ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages {canonical}) {i} = ps}} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce''')
    page_names=sorted(set(schedule))
    choice='\n'.join(f'  | {i} => page{i}.val' for i in page_names)
    choose_case='\n'.join('  next => exact hs _ _ ('+f'page{i}.property.symm ▸ hc)' for i in page_names)
    src=f'''import PageCheck
import DecodeTree

namespace W40Scheduled_{node}
open W40PackedBoard W40Numerals W40Coloring W40Rules W40Bridge

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
{tape}

def cube : List Lit := {cube}

{chr(10).join(page_defs)}

private def page : W40PageCheck.Pages
{choice}
  | _ => []

def treeCache : {{t : Tree // ((readTree {node} {entry['fuel']} {{}}).map Prod.fst).getD .leaf = t}} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
def tree := treeCache.val
def scheduleCode : Nat := {hex(codes)}

theorem checked : W40PageCheck.check page tree {width} {len(schedule)} scheduleCode = true := by
  apply W40PageCheck.beginState
  · conv => lhs; reduce
  iterate {len(schedule)}
    apply W40PageCheck.step
    · conv => lhs; reduce
  decide +kernel

private theorem models {{h : Coloring}} (hp : Packet h) (hn : ¬ Outcome h)
    (hu : UnitsHold h (W40Cases.unitsFor {str(first).lower()} {str(second).lower()}))
    (path : ∀ l ∈ cube, denseValue h l.1 = l.2) (i : Nat) (c : List Lit)
    (hc : c ∈ page i) : modelsClause (denseValue h) c := by
  have hs := W40PageCheck.models_lookup (ps := W40Grouped.pages {canonical})
    (W40Grouped.formula_sound (group := {group}) hp hn hu path)
  unfold page at hc
  split at hc
{choose_case}
  next => simp at hc

theorem outcome {{h : Coloring}} (hp : Packet h)
    (hu : UnitsHold h (W40Cases.unitsFor {str(first).lower()} {str(second).lower()}))
    (path : ∀ l ∈ cube, denseValue h l.1 = l.2) : Outcome h := by
  apply Classical.byContradiction
  intro hn
  exact W40PageCheck.sound checked (denseValue h) (models hp hn hu path)

end W40Scheduled_{node}
#print axioms W40Scheduled_{node}.checked
#print axioms W40Scheduled_{node}.outcome
'''
    if args.fast:
        src='import FastGeometry\n'+src.replace('W40Grouped.pages','W40FastGeometry.pages')
        start=src.index('  have hs := W40PageCheck.models_lookup')
        stop=src.index('  unfold page at hc',start)
        src=src[:start]+f"""  have hs := W40PageCheck.models_lookup (ps := W40FastGeometry.pages {canonical}) (v := denseValue h) (by
    rw [← W40FastGeometry.pages_eq]
    exact W40Grouped.formula_sound (group := {group}) hp hn hu path)
"""+src[stop:]
    # Upstream restricts option changes to a single declaration.
    src=src.replace('set_option maxRecDepth 100000\nset_option maxHeartbeats 50000000\n','')
    marked=('private def page','def treeCache','theorem checked','private theorem models')
    options='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 50000000 in\n'
    src='\n'.join((options+line if line.startswith(marked) else line) for line in src.split('\n'))
    args.output.write_text(src)


if __name__=='__main__':
    main()
