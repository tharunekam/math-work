"""Convert checked prime menus into exact square-clause statements for complete intervals of roots."""
import argparse,bisect,json,math
from pathlib import Path
from certified_menus import check_input

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('menus',type=Path);p.add_argument('dictionary',type=Path);p.add_argument('out',type=Path)
p.add_argument('--from-group',type=int,default=0);p.add_argument('--groups',type=int)
a=p.parse_args();out=a.out
check_input(a.menus)
source=json.loads(a.dictionary.read_bytes());offsets=source['offsets']
lookup={d:(mask,module) for d,mask,module in source['entries']}
data=[(line[0],line[1:]) for line in (list(map(int,v.split())) for v in a.menus.open())]
factors=[0]*2000001
for prime in range(2,math.isqrt(2000000)+1):
    if factors[prime]:continue
    for v in range(prime*prime,2000001,prime):
        if not factors[v]:factors[v]=prime
assert [m for m in range(1732051,2000001) if not factors[m]]==[m for m,ds in data]
headers='@[expose] public section\nnamespace SunA154258.RegisteredRanges\nopen FiniteUpper MaskedMenu MenuDictionary CertifiedMenuRow\nset_option maxRecDepth 64000\nset_option maxHeartbeats 64000000\nset_option exponentiation.threshold 2048\n'
def header(imps):return 'module\nprelude\n'+''.join('public import '+n+'\n' for n in sorted(set(imps)))+headers
def save(n,s):(out/(n+'.lean')).write_text(s+'\nend SunA154258.RegisteredRanges\n')
base='SunWholeShellProperty'
save(base,header(['SunPrimeRegistry','SunAllMenuOrigin','SunAllMenuCutoffs','SunMenuAllProducts'])+'''
def property (m : Nat) : Prop :=
  ∀ i j, 1<i → 1<j → (value i%2=1 ∨ value j%2=1) → value i+(value j)^2≤2*m →
    FiniteMenu.Below value PrimeSquareGap.Prime m (value i+(value j)^2)

def exclusion : Prop := ∀ d, 2≤d → d<2097154 → d∣MenuProducts.allProducts → d=1
''')
unit=8;total=(len(data)+unit-1)//unit
stop=min(total,a.from_group+a.groups) if a.groups is not None else total
def split(low,high,pad,cutoff,leaf):
    if high==low+1:return [pad+leaf(low)]
    mid=(low+high)//2;key=cutoff(mid)
    return [pad+f'by_cases at_{key} : m<{key}',pad+'·']+split(low,mid,pad+'  ',cutoff,leaf)+[pad+'·']+split(mid,high,pad+'  ',cutoff,leaf)
generated=[]
for g in range(a.from_group,stop):
    first=g*unit;last=min(first+unit,len(data));indices=range(first,last)
    name=f'SunShellRange{g:04d}'
    dependencies=[base]+[f'SunMenuFactorRows{i//32:03d}' for i in indices]+[lookup[d][1] for i in indices for d in data[i][1]]
    s=header(dependencies)
    for i in indices:
        m,moves=data[i];after=data[i+1][0] if i+1<len(data) else 2000001
        w=bisect.bisect_right(offsets,2*m);boundary=offsets[w]-1 if w<len(offsets) else 4000000
        es='['+', '.join(f'⟨{d},0x{lookup[d][0]}⟩' for d in moves)+']'
        pf='⟨'+', '.join(['MenuDictionary.d'+str(d) for d in moves]+['True.intro'])+'⟩'
        s+=f'''
private def es{m} : List Entry := {es}

private theorem root_{m} (no_divisor : exclusion) : property {m} := by
  have weight : product {m} es{m}=MenuProducts.weight{m} := by decide +kernel
  have divides : product {m} es{m}∣MenuProducts.allProducts := by
    rw [weight]
    exact MenuProducts.weight_{m}_divides
  have reach : facts offset es{m} := {pf}
  have cover := coverage offset MenuProducts.allProducts 2097154 {m} es{m}
    no_divisor divides (by decide +kernel) reach
  intro i j hi hj par hh
  apply OriginGrid.from_prefix {m} 4000000 {len(offsets)} {w} (union es{m}) offset PrimeSquareGap.Prime
    origin_lookup (by decide) _ (by decide +kernel) cover i j hi hj par hh
  intro k hk eq
  have bound : 2*{m}≤{boundary} := by decide
  exact cutoff_{w} ⟨k,hk⟩ (by omega)

private theorem gap_{m} (no_divisor : exclusion) (m : Nat) (low : {m}≤m) (high : m<{after})
    (prime : PrimeSquareGap.Prime m) : property m :=
  PrimeRegistry.cover_gap {m} m [{', '.join(str(factors[k]) for k in range(m+1,after))}]
    (root_{m} no_divisor) (by decide +kernel) low high prime
'''
    lo=data[first][0];hi=data[last][0] if last<len(data) else 2000001
    s+=f'\ntheorem band_{g} (no_divisor : exclusion) (m : Nat) (low : {lo}≤m) (high : m<{hi}) (prime : PrimeSquareGap.Prime m) : property m := by\n'
    s+='\n'.join(split(first,last,'  ',lambda k:data[k][0],lambda k:f'exact gap_{data[k][0]} no_divisor m (by omega) (by omega) prime'))+f'\n#print axioms band_{g}\n'
    save(name,s);generated.append(name)
(out/f'root-ranges-{a.from_group}-{stop}.json').write_text(json.dumps(dict(native_order=generated,roots_per_module=unit,group_from=a.from_group,group_end=stop,total_groups=total,whole_roots=len(data)),indent=2)+'\n')
print('Wrote',len(generated),'of',total,'registered-range modules')
