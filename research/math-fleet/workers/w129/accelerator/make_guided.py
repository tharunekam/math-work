"""Insert compact row-selection hints into a standalone H4 Lean proof."""
import argparse
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'lean'))
from assemble import read_certificate


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f'unexpected number of matches for {old}')
    return text.replace(old, new)


def main():
    p=argparse.ArgumentParser();p.add_argument('compact',type=Path)
    p.add_argument('certificate',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--width',type=int,default=32);p.add_argument('--choices',type=Path)
    args=p.parse_args();width=args.width
    atoms,rows,hints=read_certificate(args.certificate)
    first=len(rows)-len(hints); values=[]
    if args.choices:
        records=[json.loads(x) for x in args.choices.read_text().splitlines()]
        if [r[0] for r in records]!=list(range(first,len(rows))):
            raise ValueError('advice must include every row in proof order')
        for _,mask,choice,length in records:
            if not 0<mask<1<<width or not 0<=choice<=3 or length<1:
                raise ValueError('invalid search advice')
            values.append(mask+(choice<<width))
    else:
        for hs in hints:
            values.append(sum(1<<residue for residue in {j%width for j in hs}))
    codewidth=width+2 if args.choices else width
    group=64
    blocks=[]
    for j in range(0,len(values),group):
        value=sum(num << (i*codewidth) for i,num in enumerate(values[j:j+group]))
        blocks.append(hex(value))
    pattern=((1<<(width*((len(rows)+width-1)//width)))-1)//((1<<width)-1)
    priority=((1<<(4*((len(rows)+3)//4)))-1)//15
    header=f"""def rowAdvice : Array Nat := #[{','.join(blocks)}]

def adviceAt (i : Nat) : Nat :=
  let j := i - {first}
  ((rowAdvice.getD (j / {group}) 0) >>> ((j % {group}) * {codewidth})) &&& {(1<<codewidth)-1}

def permitted (a : Nat) : Nat := (a &&& {(1<<width)-1}) * {hex(pattern)}
"""
    if args.choices:
        header+=f"""
def preferred (a : Nat) : Nat :=
  let classIndex := a >>> {width}
  if classIndex = 0 then 0 else {hex(priority)} <<< (classIndex - 1)
"""
    s=args.compact.read_text()
    s=replace_once(s,'def steps : Nat → SearchState',header+'\n'+'def steps (priority : Nat) : Nat → SearchState')
    s=replace_once(s,'    let j := oneOrZero.log2','    let preferredUnits := oneOrZero &&& priority\n    let j := (if preferredUnits = 0 then oneOrZero else preferredUnits).log2')
    s=replace_once(s,'j :: steps fuel','j :: steps priority fuel')
    s=replace_once(s,'  let seed : SearchState := ⟨(1 <<< i)-1, 0,','  let a := adviceAt i\n  let seed : SearchState := ⟨((1 <<< i)-1) &&& permitted a, 0,')
    s=replace_once(s,f'  steps {2*len(atoms)} ((db i).foldl exclude seed)',f'  steps {"(preferred a)" if args.choices else "0"} {2*len(atoms)} ((db i).foldl exclude seed)')
    if len(s.encode())>512*1024: raise ValueError(f'over cap: {len(s.encode())}')
    args.output.write_text(s)
    print(len(s.encode()),'bytes',len(values),'row masks of',codewidth,'bits')

if __name__=='__main__':main()
