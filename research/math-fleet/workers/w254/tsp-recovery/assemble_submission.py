"""Assemble the exact registered step proof from the auditable component tree."""
from pathlib import Path
import argparse
import hashlib
import json
import re

def physical_simp(source, name, canonical):
    """Preserve local simp behavior using legal, explicit equation theorems."""
    prefix = name[0].lower()+name[1:]+'Eq'
    equation = canonical.split('def advance (c : Instruction)',1)[1].split(' : Registers :=',1)[1].split('\ndef run ',1)[0].strip()
    # The actual right-hand side is copied from the pinned original definition.
    basic = f"""
@[local simp] private theorem {prefix}FollowNil (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) :
    follow tour w o limit [] s=s := rfl
@[local simp] private theorem {prefix}FollowCons (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit p : Nat) (ps : List Nat) (s : Registers) :
    follow tour w o limit (p::ps) s=follow tour w o limit ps (advance (codeAt tour p) s w o limit) := rfl
@[local simp] private theorem {prefix}AlignNil (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) :
    aligned tour w o limit [] s ↔ True := Iff.rfl
@[local simp] private theorem {prefix}AlignCons (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit p : Nat) (ps : List Nat) (s : Registers) :
    aligned tour w o limit (p::ps) s ↔ s.pc=p ∧ aligned tour w o limit ps (advance (codeAt tour p) s w o limit) := Iff.rfl
@[local simp] private theorem {prefix}Update {{A B : Type}} [DecidableEq A] (f : A → B) (a : A) (v : B) (x : A) :
    Function.update f a v x=(if x=a then v else f x) := by
  by_cases e : x=a
  · subst x
    simp
  · simp [Function.update_of_ne e,e]
@[local simp] private theorem {prefix}Advance (c : Instruction) (s : Registers) (w : Nat → Nat → ℝ)
    (oracle : EdgeOracle) (limit : Nat) : advance c s w oracle limit = (
  {equation}
  ) := rfl
"""
    if name == 'Ask':
        basic += f"""
@[local simp] private theorem {prefix}Pair (o : EdgeOracle) (limit : Nat) (s : Registers) :
    answerPair o limit s=o (min limit (s.natReg 6)) (fun i j => s.query (i,j)) := rfl
@[local simp] private theorem {prefix}Label (s : Registers) (i : Nat) :
    answerLabel s i=s.natReg (s.natReg 4+i) := rfl
@[local simp] private theorem {prefix}Selected (o : EdgeOracle) (limit : Nat) (s : Registers) :
    selectedIndex o limit s = (if s.natReg 19≤s.natReg 1 ∧ answerLabel s (answerPair o limit s).1=s.natReg 15
      then (answerPair o limit s).2 else (answerPair o limit s).1) := rfl
"""
    return re.sub(r'^attribute \[local simp\].*$', lambda m: basic, source, flags=re.M)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('modules',type=Path)
    parser.add_argument('canonical_statement',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    canonical=args.canonical_statement.read_text()
    source_bytes=args.canonical_statement.read_bytes()
    oid=hashlib.sha1(b'blob '+str(len(source_bytes)).encode()+b'\0'+source_bytes).hexdigest()
    if oid!='5cb0008beead09dd728b2e92d59ea7464e4e0940':
        raise ValueError('The original registered statement differs from the pinned source.')
    done={}
    components=[]
    def visit(name):
        if name in done:
            return
        path=args.modules/(name+'.lean')
        source=path.read_text()
        done[name]=True
        for dep in re.findall(r'^import ([^\s]+)$',source,re.M):
            if (args.modules/(dep+'.lean')).is_file():
                visit(dep)
        if 'attribute [local simp]' in source:
            source=physical_simp(source,name,canonical)
        source=re.sub(r'(?<=[\w)\]])([≤≥<>])(?!=|>)',r' \1',source)
        source=re.sub(r'(?<![<=>-])([≤≥<>])(?=[\w(])',r'\1 ',source)
        lines=[ln for ln in source.splitlines() if not re.match(r'^prelude\s*$|^import |^#print axioms ',ln)]
        components.append((name,'\n'.join(lines).strip()))
    visit('Finished')
    preamble='import OMAReductions.R_mo_515627_R1\n\n/-!\nThe endpoint-pinning and cycle-shift method is due to @RGerhardt-Pressmind. This file verifies its full uniform real-register implementation, including arbitrary oracle ties.\n-/\n\n'
    full=preamble+'\n\n'.join(text for _,text in components)+'\n'
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(full)
    print(json.dumps({'components':[n for n,_ in components],'bytes':len(full.encode()),'sha256':hashlib.sha256(full.encode()).hexdigest()}))
if __name__=='__main__':
    main()
