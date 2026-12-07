"""Generate the smaller 810047 modular certificate from the already accepted core interval."""
from pathlib import Path
import json, math, re, hashlib, sys
D=Path(__file__).resolve().parent
old=Path(sys.argv[1]);new=Path(sys.argv[2]);anchor_file=Path(sys.argv[3])
assert hashlib.sha256(old.read_bytes()).hexdigest()=='136a2e4116d0a49a0d265b1624d38d0bf8a95d5bb008df6c9f02fee96d3896da'
assert hashlib.sha256(new.read_bytes()).hexdigest()=='c379dc02078f1f4d08334696d73d89187d3c20e5601611da3c8d50ba3c853cbf'
o=json.loads(old.read_bytes());n=json.loads(new.read_bytes());x=o['last_prime'];z=n['last_prime']
old_anchor=int(re.search(r'0x([a-f0-9]+)',anchor_file.read_text())[1],16)
sieve=bytearray([1])*(z+1);sieve[:2]=b'\0\0'
for p in range(2,math.isqrt(z)+1):
    if sieve[p]:sieve[p*p::p]=bytes(len(sieve[p*p::p]))
primes=[p for p in range(2,z+1) if sieve[p]]
old_n=o['prime_count']; old_width=o['gap']-1; width=n['gap']-1
assert len(primes)==len(n['residues'])==n['prime_count'] and primes[old_n-1]==x
shift=next(i for i in range(width-old_width+1) if all((a+i-b)%p==0 for p,a,b in zip(primes,o['residues'],n['residues'])))
assert all((old_anchor+a)%p==0 for a,p in zip(o['residues'],primes))
# Use prime powers to compute lcm(1,...,x). Membership is independently checked in Lean.
factor=1
for p in primes[:old_n]:
    powp=p
    while powp*p<=x:powp*=p
    factor*=powp
adjusted=old_anchor-shift; extension=0;period=1
for p,r in zip(primes[old_n:],n['residues'][old_n:]):
    residue=(-r-adjusted)*pow(factor,-1,p)%p
    k=(residue-extension)*pow(period,-1,p)%p
    extension+=k*period;period*=p
anchor=adjusted+factor*extension
assert all((anchor+r)%p==0 for r,p in zip(n['residues'],primes))
def write(name,body):
    (D/(name+'.lean')).write_text(body)
def join(terms,make):
    while len(terms)>1:terms=[make(a,b)for a,b in zip(terms[::2],terms[1::2])]+(terms[-1:]if len(terms)%2 else[])
    return terms[0]
def joins(terms,kind):
    rows=[]; counter=0
    def combine(a,b):
        nonlocal counter
        left,start,mid=a;right,mid2,end=b;assert mid==mid2
        name='node'+str(counter);counter+=1
        conclusion='d ∣ factor' if kind=='lcm' else 'HasSmallDivisor anchor 128257 d'
        rows.append(f'private theorem {name} : ∀ d, {start} ≤ d → d < {end} → {conclusion} := by\n  intro d lo hi\n  exact (Nat.lt_or_ge d {mid}).elim (fun h => {left} d lo h) (fun h => {right} d h hi)\n')
        return name,start,end
    root=join(terms,combine);return '\n'.join(rows),root
write('ExtensionConstants','prelude\nimport LcmBlocks\nnamespace W388Extension\n'
    +f'def anchor : Nat := {hex(anchor)}\ndef factor : Nat := {hex(factor)}\ndef multiplier : Nat := {hex(extension)}\nend W388Extension\n')
order=['LcmBlocks','ExtensionConstants'];lcms=[]
for i,low in enumerate(range(2,x+1,2048)):
    end=min(low+2048,x+1); blocks=[]
    for s in range(low,end,64):
        b=min(s+64,end);m=math.lcm(*range(s,b));blocks.append(f'(.leaf {b-s} {hex(m)})')
    name='LcmCoverage'+str(i);expr=join(blocks,lambda l,r:f'(.pair {l} {r})')
    write(name,'prelude\nimport ExtensionConstants\nnamespace W388Extension.'+name+'\nset_option maxRecDepth 6000\nset_option maxHeartbeats 8000000\nprivate def blocks : Block :=\n  '+expr+
        f'\ntheorem covers : ∀ d, {low} ≤ d → d < {end} → d ∣ factor := by\n  intro d lo hi\n  exact Block.sound blocks (big := factor) (start := {low}) (by decide +kernel) lo hi\n#print axioms covers\nend W388Extension.{name}\n')
    lcms.append((name+'.covers',low,end));order.append(name)
lcmtext,lr=joins(lcms,'lcm')
write('AllOldDivisors','prelude\n'+''.join('import '+n.split('.')[0]+'\n'for n,_,_ in lcms)+'namespace W388Extension\n'+lcmtext+
 f'\ntheorem all_old_divisors : ∀ d, 2 ≤ d → d ≤ {x} → d ∣ factor := by\n  intro d lo hi\n  exact {lr[0]} d lo (by omega)\n#print axioms all_old_divisors\nend W388Extension\n')
order.append('AllOldDivisors')
write('OldInterval','prelude\nimport AllOldDivisors\nimport BitNumerical769552\nnamespace W388Extension\nopen W388CoverCertificate\n'+
 f'private theorem align : anchor+{shift} = W388BitNumerical769552.anchor+factor*multiplier := by decide +kernel\n'+
 f'theorem old_interval : ∀ i, {shift+1}≤i → i<{shift+old_width+1} → HasSmallDivisor anchor {z} i := by\n'+
 f'  intro i lo hi\n  let j := i-{shift}\n  have low : 1≤j := by dsimp [j]; omega\n  have high : j≤{old_width} := by dsimp [j]; omega\n  obtain ⟨d,dt,dx,dv⟩ := W388BitNumerical769552.small_divisors j low high\n'+
 f'  have step := Nat.dvd_add dv (Nat.dvd_mul_right_of_dvd (all_old_divisors d dt dx) multiplier)\n  refine ⟨d,dt,by omega,?_⟩\n  have ix : i={shift}+j := by dsimp [j]; omega\n  have eq : anchor+i = (W388BitNumerical769552.anchor+j) + factor*multiplier := by\n    calc\n      anchor+i = (anchor+{shift})+j := by rw [ix, Nat.add_assoc]\n      _ = (W388BitNumerical769552.anchor+factor*multiplier)+j := by rw [align]\n      _ = _ := Nat.add_right_comm _ _ _\n  rw [eq]\n  exact step\n#print axioms old_interval\nend W388Extension\n')
# Extents never scan the old interior. For each flank, use bit rows representing all its positions.
segs=[]
for side,a,end in [('Left',1,shift+1),('Right',shift+old_width+1,width+1)]:
    start=a
    while start<end:
        stride=512 if start>=796542 else (1024 if start>=794494 else 2048)
        hi=min(start+stride,end);count=hi-start;owners=[-1]*count
        for j,(p,r) in enumerate(zip(primes,n['residues'])):
            for t in range((r-start)%p,count,p):
                if owners[t]<0:owners[t]=j
        assert min(owners)>=0
        offset=start-1; ro=[]
        for j in sorted(set(owners)):
            p=primes[j];r=(n['residues'][j]-offset)%p
            hits=(count-r)//p+1; assert hits>0
            ro.append(f'(.one {p} {r} {(hits-1).bit_length()})')
        name='Arm'+side+str(start);expr=join(ro,lambda l,r:f'(.merge {l} {r})')
        write(name,'prelude\nimport BitCover\nimport ExtensionConstants\nnamespace W388Extension.'+name+'\nopen W388BitCover W388CoverCertificate\nset_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\nprivate def rows : Rows :=\n  '+expr+
            f'\ntheorem covers : ∀ i, {start}≤i → i<{hi} → HasSmallDivisor anchor {z} i :=\n  Rows.coversFrom anchor {offset} {z} {count} rows (by decide +kernel) (by decide +kernel)\n#print axioms covers\nend W388Extension.{name}\n')
        segs.append((name+'.covers',start,hi));order.append(name);start=hi
terms=sorted(segs+[('old_interval',shift+1,shift+old_width+1)],key=lambda r:r[1]);glue,root=joins(terms,'arm')
write('Cover810047','prelude\nimport OldInterval\nimport PrimeProgressions\n'+''.join('import '+n.split('.')[0]+'\n' for n,_,_ in segs)+'namespace W388Extension\nopen W388CoverCertificate W388PrimeProgressions\n'+glue+
 f'\ntheorem small_divisors : ∀ n, 1 ≤ n → n ≤ {width} → HasSmallDivisor anchor {z} n := by\n  intro n lo hi\n  exact {root[0]} n lo (by omega)\n'+
 f'theorem prime_class_cover : ∃ b : Nat → Nat, ∀ n, 1 ≤ n → n ≤ {width} → ∃ p, p≤{z} ∧ PrimeByDivisors p ∧ n%p=b p%p := cover_of_small_divisors small_divisors\n#print axioms small_divisors\n#print axioms prime_class_cover\nend W388Extension\n')
order+=['OldInterval','Cover810047']
(D/'order.json').write_text(json.dumps({'width':width,'shift':shift,'cutoff':z,'old_width':old_width,'original_raw':hashlib.sha256(old.read_bytes()).hexdigest(),'extended_raw':hashlib.sha256(new.read_bytes()).hexdigest(),'modules':order,'hashes':{k:hashlib.sha256((D/(k+'.lean')).read_bytes()).hexdigest()for k in order}},indent=2)+'\n')
print(len(order),shift,len(lcms),len(segs),flush=True)
