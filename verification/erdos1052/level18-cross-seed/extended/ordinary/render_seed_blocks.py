"""Divide the private kernel computation, leaving every original public declaration verbatim."""
from pathlib import Path
import ast,re,hashlib

def render(source, stage):
    b=source.read_bytes();assert hashlib.sha256(b).hexdigest()=='730e0794f43c86abcbdba91b1463125fa61b59871fd76e1504434ce68a6eae36'
    text=b.decode()
    raw,tail=text.split('set_option maxRecDepth 12000 in\nset_option maxHeartbeats 5000000 in\nprivate theorem seeds_checked',1)
    cut=': seeds.all verifies = true := by decide +kernel\n'
    assert tail.startswith(' '+cut); public=tail[len(' '+cut):]
    rows=ast.literal_eval(raw.split('def seeds : List (Nat × Nat) := ',1)[1].strip())
    assert len(rows)==263
    narrow = raw.replace('import Init\n', '''prelude
    import Init.Data.Nat.Lemmas
    import Init.Data.Nat.Dvd
    import Init.Data.List.Lemmas
    import Init.Data.List.Notation
    import Init.Omega
    import Init.Tactics
    ''', 1)
    (stage/'Extended53SeedCore.lean').write_text(narrow+'end ExtendedSeed53\n')
    groups=[]
    for i,k in enumerate(range(0,263,12)):
        part=rows[k:k+12];m=f'Extended53SeedBlock{i:02}';g=f'chunk{i}';groups.append(g)
        contents=f'''prelude
    import Extended53SeedCore

    /-! Kernel-certified modular seed congruences for one part of the original table. -/
    namespace Extended53SeedArithmetic
    def {g} : List (Nat × Nat) := [
    '''+',\n'.join(f'  ({d}, {q})' for d,q in part)+f'''
    ]

    set_option maxRecDepth 12000 in
    set_option maxHeartbeats 5000000 in
    theorem valid{i} : {g}.all ExtendedSeed53.verifies = true := by decide +kernel
    end Extended53SeedArithmetic
    '''
        (stage/(m+'.lean')).write_text(contents)
    imports='\n'.join(f'import Extended53SeedBlock{i:02}' for i in range(len(groups)))
    groupNames=[f'Extended53SeedArithmetic.{g}' for g in groups]
    valid=[f'Extended53SeedArithmetic.valid{i}' for i in range(len(groups))]
    agg='prelude\n'+imports+'\n\n/-! Assemble the exact seed divisibilities from kernel-checked portions of the original table. -/\nnamespace ExtendedSeed53\n\nset_option maxRecDepth 20000 in\nprivate theorem seeds_checked : seeds.all verifies = true := by\n  change ('+' ++ '.join(groupNames)+').all verifies = true\n  simp only [List.all_append, '+', '.join(valid)+', Bool.and_self]\n'+public
    (stage/'ExtendedSeed53.lean').write_text(agg)


if __name__ == '__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('stage',type=Path)
    args=parser.parse_args()
    render(args.source,args.stage)
