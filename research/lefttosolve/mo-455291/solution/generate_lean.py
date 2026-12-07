"""Generate the reproducible finite data for the Lean witness from the checked coordinates."""
from pathlib import Path
from verify import make, admissible, bit

import sys
HERE=Path(__file__).parent
strict='--strict' in sys.argv
if strict:
    from strict.verify_strict import make
ROOT=HERE/'strict' if strict else HERE
(ROOT/'lean').mkdir(exist_ok=True)
base,moves=make()
v=frozenset({(22,3)});h=frozenset({(23,3)})
bb,ww,turn,q=base
seed=(bb-v,ww|h,True,1)
opening=admissible(seed,v)
assert opening is not None and opening[0]==(bb,ww,False,2)
states=[base]
caps=[]
for m in moves:
    res=admissible(states[-1],m);assert res is not None
    new,c,win=res;assert not win
    states.append(new);caps.append(c)
assert states[-1]==base
header='''import SavageStatement

/- Finite data for the 41 × 12 cycle.  Mask bit 41*y+x denotes point (x,y).
   Generated from solution/verify.py by solution/generate_lean.py. -/
namespace OMA.S_mo_455291.Cert

abbrev BoardPoint := Point 41 12
abbrev BoardSet := Stones 41 12
abbrev BoardPos := Position 41 12

def pointIndex (p : BoardPoint) : Nat := p.2.val * 41 + p.1.val

def boardSet (mask : Nat) : BoardSet :=
  Finset.univ.filter fun p => mask.testBit (pointIndex p) = true

@[simp] theorem mem_boardSet (p : BoardPoint) (mask : Nat) :
    p ∈ boardSet mask ↔ mask.testBit (pointIndex p) = true := by
  simp [boardSet]

def boardPosition (black white : Nat) (turn : Bool) (allowance : Nat) : BoardPos :=
  ⟨boardSet black, boardSet white, turn, allowance⟩

'''
s=[header]
def number(name,z):
    s.append(f'def {name} : Nat := {bit(z)}\n')
def sets(name,z):
    number(name+'Bits',z);s.append(f'def {name} : BoardSet := boardSet {name}Bits\n')
def state(label,st):
    b,w,t,q=st;sets(label+'Black',b);sets(label+'White',w)
    s.append(f'def {label} : BoardPos :=\n  ⟨{label}Black, {label}White, {str(t).lower()}, {q}⟩\n\n')
state('seed',seed);state('entry',opening[0]);sets('openingMove',v);sets('openingGone',h);s.append('\n')
for i,st in enumerate(states[:-1]):
    state('phase'+str(i),st);sets('move'+str(i),moves[i]);sets('gone'+str(i),caps[i]);s.append('\n')
s.append('end OMA.S_mo_455291.Cert\n')
(ROOT/'lean'/'SavageData.lean').write_text(''.join(s))

# Generate decreasing-path certificates for bounded sets, and the shortfall
# guards. The kernel checks all marks and all four incident grid directions.
from collections import deque
from verify import BOARD, NEAR, groups, dead, W

def mask(points):return hex(sum(1<<(y*W+x) for x,y in points))
def flood_witness(stones,holes):
    parent={};rank={};todo=deque()
    for x in sorted(stones):
        hit=sorted(holes&NEAR[x])
        if hit:
            parent[x]=hit[0];rank[x]=0;todo.append(x)
    while todo:
        x=todo.popleft()
        for y in sorted(NEAR[x]&stones):
            if y not in parent:
                parent[y]=x;rank[y]=rank[x]+1;todo.append(y)
    assert not rank or max(rank.values())<=63
    rr=sum(v<<(6*(y*W+x)) for (x,y),v in rank.items())
    pp=sum((k[1]*W+k[0])<<(9*(y*W+x)) for (x,y),k in parent.items())
    return hex(rr),hex(pp),set(parent)
def state_defs(name):
    return [name,name+'Black',name+'White']
def simp_defs(name,others=[]):
    return ', '.join(['free','own','enemy']+state_defs(name)+list(others))
def equal(name,others=[]):
    return 'by\n    ext p\n    simp ['+simp_defs(name,others)+'] <;> revert p <;> decide +kernel'
def subset(name,others=[]):
    return 'by\n    intro p hp\n    simp ['+simp_defs(name,others)+'] at hp ⊢ <;> revert p <;> decide +kernel'
def introset(name,others=[]):
    # hp may be simplified to conjunctions, all binders generalized by revert.
    return subset(name,others)
def buffer(st_name):
    return next(s for (n,s) in [('seed',seed),('entry',opening[0])]+[('phase'+str(i),x) for i,x in enumerate(states[:-1])] if n==st_name)
ft=ROOT/'lean'/'SavageConcrete.lean'
text=(HERE/'lean'/'SavageConcrete.lean').read_text().split('-- Generated concrete certificates.')[0].replace('end OMA.S_mo_455291.Cert\n','')
out=['-- Generated concrete certificates.\n']
def put(x=''):out.append(x+'\n')
def bounded(name,S,H,D):
    r,p,L=flood_witness(S,H)
    assert L==S-D
    put(f'private theorem {name} : bounded (boardSet {mask(S)}) (boardSet {mask(H)}) = boardSet {mask(D)} := by')
    put(f'  exact bounded_mask {r} {p} (by decide +kernel) (by decide +kernel) (by decide +kernel)')
    put()
def seed_live(suffix,col):
    S=seed[0 if col else 1];H=BOARD-seed[0]-seed[1];D=frozenset()
    nm=f'seed{suffix}Live';bounded(nm+'Raw',S,H,D)
    put(f'theorem {nm} : bounded seed{suffix} (Finset.univ \\ (seedBlack ∪ seedWhite)) = ∅ := by')
    put(f'  have he : (Finset.univ \\ (seedBlack ∪ seedWhite) : BoardSet) = boardSet {mask(H)} := '+equal('seed'))
    put('  rw [he]');put(f'  have hv := {nm}Raw')
    put('  have hz : boardSet 0 = ∅ := by ext p; simp [boardSet]')
    put('  rw [← hz]');put('  exact hv');put()
seed_live('Black',True);seed_live('White',False)
put('theorem seed_disjoint : Disjoint seedBlack seedWhite := by')
put('  apply Finset.disjoint_left.mpr')
put('  intro p hp; simp [seedBlack, seedWhite] at hp ⊢ <;> revert p <;> decide +kernel')
put('theorem seed_equal_card : seedBlack.card = seedWhite.card := by decide +kernel\n')
move_obligations=[('seed',seed,'openingMove',v,'openingGone',h,'entry'),
                  ('entry',opening[0],'move0',moves[0],'gone0',caps[0],'phase1')]+[
    ('phase'+str(i),states[i],'move'+str(i),moves[i],'gone'+str(i),caps[i],'phase'+str((i+1)%6)) for i in range(6)]
for nm,st,mn,M,dn,D,nn in move_obligations:
    B,A,tr,q=st; S,E=(B,A) if tr else (A,B); F=BOARD-S-E; H=F-M; H2=H|D
    bounded(nm+'EnemyRaw',E,H,D);bounded(nm+'OwnRaw',S|M,H2,frozenset())
    put(f'theorem {nm}_captured : captured {nm} {mn} = {dn} := by')
    put(f'  have he : free {nm} \\ {mn} = boardSet {mask(H)} := '+equal(nm,[mn]))
    put(f'  rw [captured, he]; exact {nm}EnemyRaw');put()
    put(f'theorem {nm}_legal : legalPlacement {nm} {mn} := by')
    put(f'  have he : (free {nm} \\ {mn}) ∪ {dn} = boardSet {mask(H2)} := '+equal(nm,[mn,dn]))
    put(f'  have hu : own {nm} ∪ {mn} = boardSet {mask(S|M)} := '+equal(nm,[mn]))
    put('  refine ⟨?_, by decide +kernel, ?_⟩')
    put('  · '+subset(nm,[mn])[3:].lstrip())
    put(f'  · rw [{nm}_captured, he, hu]')
    put('    have hz : boardSet 0 = ∅ := by ext p; simp [boardSet]')
    put(f'    rw [← hz]; exact {nm}OwnRaw');put()
    put(f'theorem {nm}_continues : captured {nm} {mn} = ∅ ∨ (enemy {nm} \\ captured {nm} {mn}).Nonempty := by')
    put(f'  rw [{nm}_captured]; right; decide +kernel')
    put(f'theorem {nm}_after : afterMove {nm} {mn} = {nn} := by')
    put(f'  simp only [afterMove, {nm}_captured]')
    put('  apply positionByFields')
    for k in range(2):put('  · '+equal(nm,[mn,dn]+state_defs(nn))[3:].lstrip())
    put('  · rfl')
    put('  · decide +kernel')
    put()
    if len(M)==q:
        put(f'theorem {nm}_plays : plays {nm} {mn} :=')
        put(f'  plays_of_full {nm}_legal (by decide +kernel) {nm}_continues\n')
def cell(p):return f'(⟨{p[0]},{p[1]}⟩ : BoardPoint)'
def apply_covered(goal,ctx,revars):
    return 'simp ['+', '.join(ctx)+'] at '+goal+' <;> revert '+revars+' <;> decide +kernel'
for phase in [0,3]:
    st=states[phase];nm=f'phase{phase}'; mn=f'move{phase}'
    black,white,tr,q=st; own,enemy=(black,white) if tr else (white,black)
    F=BOARD-own-enemy
    safe=set();blocks=[];traps=[]
    for row in range(2):
        for col in range(5):
            base={(6+7*col+x,6*row+y) for x in range(7) for y in range(6)}
            eyes=sorted({(6+7*col+x,6*row+y) for x in (1,3,5) for y in (1,3)})
            pocket=None
            if strict and col==0:
                eyes.remove((7,6*row+3));eyes.append((7,6*row+4));eyes.sort()
                pocket=(7,6*row+2)
            core=base-set(eyes)-({pocket} if pocket else set())
            if core<=enemy:
                if pocket:
                    traps.append(((7,6*row+1),{(7,6*row+1),pocket}))
                safe|=core;blocks.append((core,eyes))
            elif col>0:traps.append(((7+7*col,1+6*row),base))
    assert len(blocks)==5 and len(traps)==(5 if strict else 4)
    for j,(core,eyes) in enumerate(blocks):
        group=f'{nm}Group{j}';eyeMask=mask(eyes);cm=mask(core);em=mask(enemy)
        for k,r in enumerate(eyes):
            rr,pp,L=flood_witness(core,{r});assert L==core
            hm=mask({r});point=cell(r)
            put(f'private theorem {group}Eye{k} : boardSet {cm} ⊆ liveStage (enemy {nm}) {{{point}}} 63 := by')
            put(f'  have hs : boardSet {hm} = {{{point}}} := '+equal(nm))
            put(f'  rw [← hs]; exact live_mask {rr} {pp} (by decide +kernel) (by decide +kernel)')
        put(f'private theorem {group}Guard (m : BoardSet) (hc : m.card ≤ {nm}.allowance) :')
        put(f'    Disjoint (boardSet {cm}) (captured {nm} m) := by')
        put(f'  apply guard_disjoint_bounded (W := boardSet {eyeMask}) (n := 63) (by decide)')
        put('  · '+subset(nm)[3:].lstrip())
        put(f'  · have hh : (boardSet {eyeMask}).card = 6 := by decide +kernel')
        put(f'    rw [hh]; change m.card ≤ 5 at hc; omega')
        put(f'  · intro r hr')
        cases=' ∨ '.join('r = '+cell(r) for r in eyes)
        put(f'    have hh : {cases} := by')
        put('      simp only [mem_boardSet] at hr; revert r; decide +kernel')
        put('    rcases hh with '+' | '.join('rfl' for r in eyes))
        for k in range(6):put(f'    '+('· ')+f'exact {group}Eye{k}')
        put()
    sm=mask(safe)
    put(f'private def {nm}Trap (z : BoardPoint) : Nat :=')
    for xy,D in traps:put(f'  if pointIndex z = {xy[1]*W+xy[0]} then {mask(D)} else')
    put('  (1 : Nat) <<< pointIndex z');put()
    edge=f'adjacent p (neighbor p i) → marked ({nm}Trap z) (neighbor p i) ∨ marked {sm} (neighbor p i)'
    put(f'private def {nm}TrapPointOK (z p : BoardPoint) : Bool := decide (∀ i : Fin 4, {edge})')
    put(f'private def {nm}TrapOK (z : BoardPoint) : Bool := decide (∀ p : BoardPoint, marked ({nm}Trap z) p → {nm}TrapPointOK z p = true)')
    put(f'private theorem {nm}TrapBoundary : ∀ z : BoardPoint, marked {mask(F)} z → ¬ marked {mask(moves[phase])} z →')
    put(f'    ∀ p : BoardPoint, marked ({nm}Trap z) p → ∀ i : Fin 4, {edge} := by')
    put(f'  have raw : ∀ z : BoardPoint, marked {mask(F)} z → ¬ marked {mask(moves[phase])} z → {nm}TrapOK z = true := by decide +kernel')
    put(f'  intro z hz hzbad p hp')
    put(f'  have good : ∀ p : BoardPoint, marked ({nm}Trap z) p → {nm}TrapPointOK z p = true := of_decide_eq_true (raw z hz hzbad)')
    put(f'  exact of_decide_eq_true (good p hp)')
    put(f'theorem {nm}_plays : plays {nm} {mn} := by')
    put(f'  refine ⟨{nm}_legal, ?_, {nm}_continues⟩')
    put('  intro m hlegal')
    put(f'  apply Finset.card_le_card')
    put(f'  apply legal_subset_of_traps (safeStones := boardSet {sm}) (s := {nm}) (allowed := {mn})')
    put(f'  · apply Finset.disjoint_left.mpr; intro p hp')
    put(f'    simp [{simp_defs(nm)}] at hp ⊢ <;> revert p <;> decide +kernel')
    put('  · '+subset(nm)[3:].lstrip())
    put('  · intro m _ hsize')
    put('    apply Finset.disjoint_left.mpr; intro p hp hcap')
    cases=' ∨ '.join('p ∈ boardSet '+mask(core) for core,eyes in blocks)
    put(f'    have hh : {cases} := by')
    put('      clear hcap; simp only [mem_boardSet] at hp ⊢; revert p; decide +kernel')
    put('    rcases hh with '+' | '.join('hh' for _,_ in blocks))
    for j in range(5):put(f'    · exact Finset.disjoint_left.mp ({nm}Group{j}Guard m hsize) hh hcap')
    put('  · intro z hz hzbad')
    put(f'    refine ⟨boardSet ({nm}Trap z), ?_, ?_, ?_⟩')
    put(f'    · '+apply_covered('hz hzbad ⊢',[simp_defs(nm,[mn])],'z'))
    put(f'    · intro p hp')
    put(f'      '+apply_covered('hz hzbad hp ⊢',[simp_defs(nm,[mn])],'z p'))
    put(f'    · intro p hp r ha; obtain ⟨i,rfl⟩ := adjacent_neighbor ha')
    put(f'      have hf : free {nm} = boardSet {mask(F)} := '+equal(nm).replace('    ext','        ext').replace('    simp','        simp'))
    put(f'      rw [hf] at hz')
    put(f'      obtain h := {nm}TrapBoundary z ((mem_boardSet _ _).mp hz) (fun hm => hzbad ((mem_boardSet _ _).mpr hm)) p ((mem_boardSet _ _).mp hp) i ha')
    put(f'      exact h.elim (fun h => Or.inl ((mem_boardSet _ _).mpr h)) (fun h => Or.inr ((mem_boardSet _ _).mpr h))')
    put('  · exact hlegal');put()
put('end OMA.S_mo_455291.Cert')
ft.write_text(text+''.join(out))
