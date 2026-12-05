"""Emit the pinned LRAT check and the decoder that binds numeric IDs to cardinality gates."""
import json,re
from pathlib import Path

def seq(xs):return '['+','.join(str(x) for x in xs)+']'
def arr(xs):return '#'+seq(xs)
def ctor(t):
    tag,*args=t
    return '.'+tag+' '+' '.join(seq(p) if isinstance(p,list) else str(p) for p in args)
def emit(directory,namespace):
    if not re.fullmatch('[A-Z][A-Za-z0-9]*',namespace):raise ValueError(namespace)
    m=json.loads((directory/'model.json').read_text())
    out=['import FleetHelpers.CardinalityCNF','import Std.Tactic.BVDecide.LRAT','',
         f'namespace FleetHelpers.{namespace}','open Std.Sat FleetHelpers.CardinalityCNF',
         'open Std.Tactic.BVDecide.LRAT','set_option maxRecDepth 150000','set_option maxHeartbeats 80000000',
         'set_option Elab.async false','']
    def itemlines(label,typ,terms,array=False):
        out.append(f'def {label} : {typ} := '+('#[' if array else '['))
        out.extend('  '+s+(',' if i+1<len(terms) else '') for i,s in enumerate(terms))
        out.append(']')
    itemlines('rows','Array (CNF.Clause Nat)',[seq(f'({abs(v)-1},{str(v>0).lower()})' for v in c) for c in m['clauses']],True)
    out.append('def indexed : CNF Nat := ⟨rows⟩')
    itemlines('dictionary','Array Wire',[ctor(t) for t in m['wires']],True)
    out.append('def decode (i : Nat) : Wire := dictionary[i]?.getD (.bit 0)')
    itemlines('gates','List Gate',[ctor(t) for t in m['gates']])
    itemlines('requirements','List Requirement',[ctor(t) for t in m['requirements']])
    actions=[]
    for row in (directory/'proof.lrat').read_text().splitlines():
        tok=row.split()
        if tok[1]=='d':actions.append('.del '+arr(map(int,tok[2:-1])));continue
        lits=list(map(int,tok[1:]));cut=lits.index(0);clause=lits[:cut];hints=lits[cut+1:-1]
        if any(h<0 for h in hints):raise ValueError('RAT step requires separate output support')
        if not clause:actions.append('.addEmpty '+tok[0]+' '+arr(hints))
        else:actions.append('.addRup '+tok[0]+' '+arr(clause)+' '+arr(hints))
    itemlines('actions','Array IntAction',actions,True)
    out+=['theorem shape : indexed.relabel decode = formula gates requirements := by decide +kernel',
          'theorem refute : indexed.Unsat := check_sound actions indexed (by decide +kernel)',
          'theorem exclude (a : Nat → Bool) (h : ∀ r ∈ requirements, Satisfies a r) : False :=',
          '  impossible indexed decode gates requirements shape refute a h','#print axioms exclude',f'end FleetHelpers.{namespace}','']
    return '\n'.join(out)
