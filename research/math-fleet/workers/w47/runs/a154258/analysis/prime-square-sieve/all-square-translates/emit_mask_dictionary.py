"""Compile the shared sparse displacement dictionary and a common original-offset grid."""
import argparse,bisect,json
from pathlib import Path
from certified_menus import check_input

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('menus',type=Path)
parser.add_argument('out',type=Path)
args=parser.parse_args();out=args.out
check_input(args.menus)
fib=[0,1]
while fib[-1]<2000001**2:fib.append(sum(fib[-2:]))
sums={}
for i,x in enumerate(fib[2:],2):
    for j,y in enumerate(fib[2:],2):
        if x<2000001**2 and y<=2000000 and (x%2 or y%2):
            sums.setdefault(x+y*y,(i,j))
offsets=sorted(n for n in sums if n<=4000000)
rows=[(v[0],v[1:]) for v in (list(map(int,l.split())) for l in args.menus.open())]
ds=sorted({d for _,g in rows for d in g})
prefix='module\nprelude\n';section='@[expose] public section\nnamespace SunA154258.MenuDictionary\nopen FiniteUpper MaskedMenu\nset_option maxRecDepth 32000\nset_option maxHeartbeats 32000000\n'
end='\nend SunA154258.MenuDictionary\n'
def header(modules):return prefix+''.join('public import '+n+'\n' for n in modules)+section
def save(name,s):(out/(name+'.lean')).write_text(s+end)
def arr(xs):return '#['+', '.join(str(v) for v in xs)+']'
n=len(offsets);r=next(i for i,x in enumerate(fib) if x>4000000);c=next(i for i,x in enumerate(fib) if x*x>4000000)
idx={h:k for k,h in enumerate(offsets)}
grid=[idx.get(fib[i]+fib[j]**2,n) for i in range(r) for j in range(c)]
name='SunAllMenuData';order=[name]
s=header(['SunOriginGrid'])+f'''
def offsets : Array Nat := {arr(offsets)}
def offset (k : Nat) : Nat := offsets[k]?.getD 0
def fibonacci : Array Nat := {arr(fib)}
def lookup (k : Nat) : Nat := fibonacci[k]?.getD 0
def originIndex : Array Nat := {arr(grid)}
'''
save(name,s)
def tree(lo,hi,pad,leaf):
    if hi==lo+1:return [pad+f'have eq : i = {lo} := by omega',pad+'subst i',pad+leaf(lo)]
    mid=(lo+hi)//2
    return [pad+f'by_cases c{mid} : i<{mid}',pad+'·']+tree(lo,mid,pad+'  ',leaf)+[pad+'·']+tree(mid,hi,pad+'  ',leaf)
name='SunAllMenuFibonacci';s=header([order[0]])+f'\ntheorem fibonacci_value (i : Nat) (lim : i<{len(fib)}) : lookup i=value i := by\n'
s+='\n'.join(tree(0,len(fib),'  ',lambda i:'decide +kernel'))+'\n#print axioms fibonacci_value\n'
save(name,s);order.append(name)
originrows=[]
for i in range(r):
    name=f'SunAllMenuOrigin{i:02d}';originrows.append(name)
    if i<22:
        save(name,header([order[0]])+f'theorem origin_{i} : ∀ j : Fin {c}, OriginGrid.check 4000000 {c} {n} offset originIndex {i} j.val=true := by decide +kernel\n')
    elif i<25:
        save(name,header(['SunAllMenuFibonacci'])+f'''
private theorem fast_{i} : ∀ j : Fin {c}, OriginGrid.checkUsing lookup 4000000 {c} {n}
    offset originIndex {i} j.val=true := by decide +kernel
theorem origin_{i} (j : Fin {c}) : OriginGrid.check 4000000 {c} {n} offset originIndex {i} j.val=true :=
  OriginGrid.from_lookup (fibonacci_value {i} (by decide))
    (fibonacci_value j.val (by have h:=j.isLt; omega)) (fast_{i} j)
''')
    else:
        sub=[]
        for lo in range(0,c,3):
            subname=f'{name}Cells{lo:02d}';sub.append(subname)
            code=header(['SunAllMenuFibonacci'])
            for j in range(lo,min(lo+3,c)):
                code+=f'\ntheorem cell_{i}_{j} : OriginGrid.checkUsing lookup 4000000 {c} {n} offset originIndex {i} {j}=true := by decide +kernel\n'
            save(subname,code)
        order+=sub
        s=header(sub)+f'''
theorem origin_{i} (j : Fin {c}) : OriginGrid.check 4000000 {c} {n} offset originIndex {i} j.val=true := by
  apply OriginGrid.from_lookup (fib:=lookup) (i:={i}) (j:=j.val)
    (fibonacci_value {i} (by decide)) (fibonacci_value j.val (by have h:=j.isLt; omega))
  have lim:=j.isLt
'''
        branches=tree(0,c,'  ',lambda j:f'exact cell_{i}_{j}')
        s+='\n'.join(l.replace(' : i =',' : j.val =').replace(' : i<',' : j.val<').replace('subst i','rw [eq]') for l in branches)+'\n'
        save(name,s)
name='SunAllMenuOrigin';s=header(originrows)
s+=f'''theorem origin_lookup (i j : Nat) (hi : 1<i) (hj : 1<j)
    (par : value i%2=1 ∨ value j%2=1) (low : value i+(value j)^2≤4000000) :
    ∃ k, k<{n} ∧ offset k=value i+(value j)^2 := by
  apply OriginGrid.origin 4000000 {r} {c} {n} offset originIndex (by decide +kernel) (by decide +kernel) _ i j hi hj par low
  intro term j
  have lim := term.isLt
'''
grid_tree=tree(0,r,'  ',lambda i:f'exact origin_{i} j')
s+='\n'.join(line.replace(' : i =',' : term.val =').replace(' : i<',' : term.val<').replace('subst i','rw [eq]') for line in grid_tree)+'\n#print axioms origin_lookup\n'
save(name,s);order+=originrows+[name]
widths=sorted({bisect.bisect_right(offsets,2*m) for m,_ in rows})
name='SunAllMenuCutoffs';s=header(['SunAllMenuData'])
for width in widths:
    hi=offsets[width]-1 if width<n else 4000000
    low_name='low' if width<n else '_low'
    s+=f'\ntheorem cutoff_{width} (k : Fin {n}) ({low_name} : offset k.val≤{hi}) : k.val<{width} := by\n'
    if width==n:
        s+='  exact k.isLt\n'
    else:
        s+='  have top:=k.isLt\n'
        for j in range(width,n):
            s+=f'  by_cases eq{j} : k.val={j}\n  · rw [eq{j}] at low\n    have exact_offset : offset {j}={offsets[j]} := by decide +kernel\n    omega\n'
        s+='  omega\n'
save(name,s);order.append(name)
hits=0;masks={};batch=[];work=0;groups=[];dictmeta=[]
def flush():
    global batch,work
    if not batch:return
    name=f'SunAllMenuMask{len(groups):04d}'
    s=header(['SunAllMenuFibonacci'])+'set_option exponentiation.threshold 2048\n';groups.append(name)
    for d,choices,bits in batch:
        s+=f'\nprivate def hits{d} : List Hit := ['+', '.join('⟨'+','.join(map(str,x))+'⟩' for x in choices)+']\n'
        s+=f'''theorem d{d} : Covers offset (Reaches {d}) 0x{bits:x} := by
  have facts := fast_rows offset lookup {len(fib)} {d} hits{d} fibonacci_value (by decide +kernel)
  exact facts
'''
        dictmeta.append([d,f'{bits:x}',name])
    save(name,s);batch=[];work=0
for d in ds:
    choices=[(k,*sums[h+d]) for k,h in enumerate(offsets) if h+d in sums]
    if work+len(choices)>95:flush()
    bits=sum(1<<k for k,_,_ in choices);masks[d]=bits;hits+=len(choices);batch.append((d,choices,bits));work+=len(choices)
flush()
for m,choices in rows:
    cover=0
    for d in choices:cover|=masks[d]
    width=bisect.bisect_right(offsets,2*m)
    assert cover&((1<<width)-1)==(1<<width)-1
(out/'dictionary-data.json').write_text(json.dumps(dict(offsets=offsets,entries=dictmeta),separators=(',',':'))+'\n')
(out/'dictionary-plan.json').write_text(json.dumps(dict(roots=len(rows),displacements=len(ds),witness_pairs=hits,distinct_offsets=n,original_rows=r,original_columns=c,widths=widths,mask_modules=len(groups),order=order+groups),indent=2)+'\n')
print(len(ds),hits,n,len(groups),widths)
