"""Compress all mod-47 output anchors into one word per multiplicative coset."""
from pathlib import Path
import hashlib,json,math
root=Path(__file__).resolve().parent
owners=(2,3,23,11,13)
base=5
powers=[pow(base,e,47) for e in range(46)]
assert sorted(powers)==list(range(1,47))
logs={x:e for e,x in enumerate(powers)}
period={p:46//math.gcd(46,logs[p])for p in owners}
sizes=(1,2,23,46)
words={d:[sum(1<<x for x,e in logs.items()if e%d==r)for r in range(d)]for d in sizes}
def coset_word(p,c,g,r):
    if c==0:return 1
    modulus=(46//period[p])*g
    if modulus not in words:return (1<<47)-1
    return words[modulus][(logs[c]+logs[p]*r)%modulus]
verified=0
for p in owners:
    for c in range(47):
        for g in sizes:
            if period[p]%g:continue
            for e in range(period[p]):
                assert coset_word(p,c,g,e%g)>>((pow(p,e,47)*c)%47)&1
                verified+=1
def lean():
    pack=lambda values,width:hex(sum(v<<(width*i)for i,v in enumerate(values)))
    sl=['import Init','namespace Owner36OrbitWords','',
        'def owners : List Nat := [2,3,23,11,13]',
        'def divisors : List Nat := [1,2,23,46]',
        'def period47 (p : Nat) : Nat := if p=2 || p=3 then 23 else 46',
        'def discreteLog (x : Nat) : Nat := ('+pack([logs.get(i,0)for i in range(47)],6)+' >>> (6*x))%64',
        '', 'private def packedCosets : Nat → Nat']
    sl.extend(f'  | {d} => {pack(words[d],47)}' for d in sizes)
    sl.extend(['  | _ => 0','','def word (p c g r : Nat) : Nat :=',
        '  if c=0 then 1 else',
        '    let m := 46/period47 p*g',
        '    if m ∈ divisors then',
        '      let k := (discreteLog c + discreteLog p*r)%m',
        '      (packedCosets m >>> (47*k))%2^47',
        '    else 2^47-1','',
        'def checked (p : Nat) : Bool :=',
        '  (List.range 47).all fun c => divisors.all fun g =>',
        '    (List.range (period47 p)).all fun e =>',
        '      (word p c g (e%g)).testBit (((p^e%47)*c)%47)',''])
    # A fallback for g not in divisors is handled in the generic consumer.
    for p in owners:
        sl+=['set_option maxHeartbeats 0 in',f'private theorem checked{p} : checked {p} = true := by decide +kernel','']
    sl+=['theorem word_mem {p c g e : Nat} (owner : p ∈ owners) (hc : c<47)',
         '    (gg : g ∈ divisors) (he : e < period47 p) :',
         '    (word p c g (e%g)).testBit (((p^e%47)*c)%47) = true := by',
         '  have cert : checked p = true := by',
         '    simp [owners] at owner',
         '    rcases owner with rfl|rfl|rfl|rfl|rfl']
    sl += [f'    · exact checked{p}' for p in owners]
    sl += ['  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert',
          '    c (List.mem_range.mpr hc)) g gg) e (List.mem_range.mpr he)','','end Owner36OrbitWords','']
    return '\n'.join(sl)
if __name__=='__main__':
    dest=root/'Owner36OrbitWords.lean';dest.write_text(lean())
    result=dict(base=base,periods=period,packed_coset_words=sum(sizes),checked_orbit_constraints=verified,
        sha256=hashlib.sha256(dest.read_bytes()).hexdigest())
    (root/'coset-orbit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)
