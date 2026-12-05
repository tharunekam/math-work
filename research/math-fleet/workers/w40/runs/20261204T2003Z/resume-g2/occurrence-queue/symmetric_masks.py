"""Put each reflected, sign-reversed label next to its mate; adjacent bit swaps suffice for all 150 masks."""
import re

def convert(s):
    def read(name):
        return [int(v,0) for v in re.search('(?m)^def '+name+r' : Array Nat := #\[([^\]]+)\]',s)[1].split(',')]
    def opposite(w):
        a,b,c=(w>>9)%16,(w>>5)%16,(w>>1)%16
        return 2*((15-c)*256+(15-b)*16+15-a)+(1-w%2)
    old=read('symbols');ds=read('directMasks');rs=read('reversedMasks')
    keys=[w for k in sorted(old) if k<opposite(k) for w in (k,opposite(k))]
    assert set(keys)==set(old) and len(keys)==len(old)
    def remap(m):
        return sum(1<<j for j,k in enumerate(keys) if (m>>old.index(k))&1)
    evens=sum(1<<i for i in range(0,len(keys),2));direct=[remap(m) for m in ds]
    assert [((d&evens)<<1)|((d>>1)&evens) for d in direct]==list(map(remap,rs))
    def arr(name,vs):
        return 'def '+name+' : Array Nat := #['+','.join(min([hex(x),str(x)],key=len) for x in vs)+']'
    s=re.sub('(?m)^def symbols : Array Nat := .*$',arr('symbols',keys),s)
    s=re.sub('(?m)^def directMasks : Array Nat := .*$',arr('directMasks',direct),s)
    s=re.sub('(?m)^def reversedMasks : Array Nat := .*$',f'def evenBits : Nat := {hex(evens)}',s)
    s=s.replace('def reversed (n : Nat) := (reversedMasks[n]?).getD 0','def reversed (n : Nat) :=\n  let d := direct n\n  ((d &&& evenBits) <<< 1) ||| ((d >>> 1) &&& evenBits)')
    return s
