from pathlib import Path
p=Path(__file__).resolve().parent
def join(xs):
    if len(xs)==1:return xs[0]
    k=len(xs)//2
    return '(cover_join '+join(xs[:k])+' '+join(xs[k:])+')'
def save(name,imports,body):
    (p/(name+'.lean')).write_text('module\nprelude\n'+''.join('public import '+x+'\n' for x in imports)+'\n@[expose] public section\nnamespace A154258.CoreShell32\n'+body+'\nend A154258.CoreShell32\n')
groups=[]
for a in range(0,355,16):
    b=min(355,a+16)
    rows=list(range(a,b))
    name=f'CoreShell32Cover{a:03d}'
    groups.append(name)
    body=[]
    for i in rows:
        body.append(f'theorem semantic{i:03d} : Covers {i} {i+1} :=\n  cover_one {i} (fun j h => witness_of_test h (row{i:03d} j (Nat.zero_le _) (eligible_bounds h).2))\n')
    body.append(f'theorem cover{a:03d} : Covers {a} {b} :=\n  '+join([f'semantic{i:03d}' for i in rows])+'\n')
    save(name,['CoreShell32Coverage']+[f'CoreShell32Row{i:03d}' for i in rows],'\n'.join(body))
save('CoreShell32AllWitnesses',groups,'theorem all_rows : Covers 0 355 :=\n  '+join([f'cover{i:03d}' for i in range(0,355,16)])+'\n\ntheorem every_eligible_pair {i j : Nat} (h : Eligible i j) : Witness i j :=\n  all_rows i (Nat.zero_le _) (eligible_bounds h).1 j h\n\n#print axioms every_eligible_pair\n')
