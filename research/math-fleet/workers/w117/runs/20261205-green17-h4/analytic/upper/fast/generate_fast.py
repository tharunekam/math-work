"""Generate exact kernel checks for the 23-cell finite maximum."""
from pathlib import Path
from functools import cache

@cache
def visits(n,left,blocked,k):
    if n<k or k==0: return 1
    return 1+visits(n-1,left<<1,blocked>>1,k)+(0 if blocked&1 else visits(n-1,(left<<1)|2,(blocked|left)>>1,k-1))

decls=[]
def emit(n,left,blocked,k):
    count=visits(n,left,blocked,k)
    if count<=160:
        rhs='by decide +kernel'
    else:
        skip=emit(n-1,left<<1,blocked>>1,k)
        if blocked&1:
            rhs=f'blockedSkip {n-1} {left} {blocked} {k-1} (by decide) node{skip}'
        else:
            take=emit(n-1,(left<<1)|2,(blocked|left)>>1,k-1)
            rhs=f'join {n-1} {left} {blocked} {k-1} node{skip} node{take}'
    num=len(decls)
    decls.append(f'theorem node{num} : go {n} {left} {blocked} {k} = false := {rhs}')
    return num
root=emit(23,0,0,10)
mods=['FastUpper','FastStep']
for i in range(0,len(decls),32):
    name=f'FastPart{i//32:02}'
    source=[f'import {mods[-1]}','','namespace Green17Upper.Fast','set_option maxRecDepth 100000','set_option maxHeartbeats 0','']+decls[i:i+32]+['','end Green17Upper.Fast','']
    Path(f'{name}.lean').write_text('\n'.join(source))
    mods.append(name)
Path('Upper23.lean').write_text(f'import {mods[-1]}\n\nnamespace Green17Upper\n\ntheorem nine_in_23 (f : Nat → Bool) (free : NoAP f 23) : tally f 0 23 ≤ 9 :=\n  Fast.upper_of_empty Fast.node{root} f free\n\n#print axioms nine_in_23\nend Green17Upper\n')
Path('fast-modules.txt').write_text('\n'.join(mods+['Upper23','UpperGlobal'])+'\n')
print(f"{visits(23,0,0,10)} visits, {len(decls)} kernel subclaims, {len(mods)-2} slice modules")
