"""Generate reflected Lean checks for the sharp five- and six-residual thresholds."""
from argparse import ArgumentParser
from pathlib import Path
import json
from find import catalogue

def lean(module,imports,ns,body,decls=()):
    return ("module\n\n"+''.join('public import '+i+'\n' for i in imports)+
            "\n@[expose] public section\nnamespace A154258.Pairwise."+ns+"\n\n"+
            '\n\n'.join(body)+"\n\nend A154258.Pairwise."+ns+"\n"+
            ''.join('\n#print axioms A154258.Pairwise.'+ns+'.'+d+'\n' for d in decls))
def numfun(name,typ,entries,default):
    return 'def '+name+' : Nat → '+typ+'\n'+''.join(f'  | {i} => {v}\n' for i,v in entries)+'  | _ => '+default

def emit(cert,small,dest):
    d=json.loads(cert.read_text());a=json.loads(small.read_text());k=d['k']
    M=d['wheel'];H=max(max(row) for row in d['families'])
    threshold=a['largest_failure']+1
    cat=catalogue(H+2)
    fib=[0,1]
    while fib[-1]<=H+2:fib.append(fib[-1]+fib[-2])
    smallrows={int(n):sorted(fib[s]+fib[t]**2 for s,t in st) for n,st in a['witnesses'].items() if int(n)>=threshold}
    assert all(n in smallrows for n in range(threshold,H+3))
    xs=sorted(set.union(*(set(x) for x in d['families']),*(set(x) for x in smallrows.values())))
    ns='K'+str(k);prefix='Wheel'+str(k);dest.mkdir(exist_ok=True,parents=True)
    chunks=[sum(v*64**j for j,v in enumerate(d['class_to_family'][i:i+16])) for i in range(0,M,16)]
    assert len(d['families'])<=64
    body=['def pool : List Nat := '+str(xs),numfun('fam','List Nat',enumerate(d['families']),'[]'),
          numfun('blockCode','Nat',enumerate(chunks),'0'),
          'def chosen (r : Nat) : List Nat := fam ((blockCode (r/16) / (64^(r%16))) % 64)',
          numfun('finiteChoice','List Nat',sorted(smallrows.items()),'[]'),
          f'def wideTest (r : Nat) : Bool := decide (WheelOK {k} {H} {M} r (chosen r)) && (chosen r).all (fun x => decide (x∈pool))',
          f'def smallTest (n : Nat) : Bool := decide (SmallOK {k} n (finiteChoice n)) && (finiteChoice n).all (fun x => decide (x∈pool))']
    proof=['theorem pool_sound (x : Nat) (hx : x∈pool) : NaturalShift x := by',
           '  simp only [pool,List.mem_cons,List.not_mem_nil,or_false] at hx',
           '  rcases hx with '+' | '.join('rfl' for _ in xs)]
    for b in xs:
        s,t=cat[b];which='inl' if fib[s]%2 else 'inr'
        proof.append(f'  · exact ⟨{s},{t},by decide,by decide,Or.{which} (Nat.odd_iff.mpr (by decide)),by decide⟩')
    body.append('\n'.join(proof))
    dest.joinpath(prefix+'Data.lean').write_text(lean(prefix+'Data',['WheelTransfer'],ns,body))
    def groups(stem,lo,hi,test):
        groups=[]
        for j,start in enumerate(range(lo,hi,32)):
            n=min(32,hi-start);name=f'{stem}{j:02d}'
            body=[f'theorem {name}_ok : (List.range {n}).all (fun j => {test} ({start}+j)) = true := by decide']
            body.append(f'''theorem {name} (r : Nat) (hl : {start}≤r) (hu : r<{start+n}) : {test} r = true := by
  have hm : r-{start} ∈ List.range {n} := List.mem_range.mpr (by omega)
  have checked := List.all_eq_true.mp {name}_ok (r-{start}) hm
  simpa only [show {start}+(r-{start})=r by omega] using checked''')
            groups.append((name,body,start,start+n))
        return groups
    wide=groups('wide',0,M,'wideTest');tiny=groups('small',threshold,H+3,'smallTest');allgroups=wide+tiny
    units=[]
    for j,i in enumerate(range(0,len(allgroups),5)):
        mod=f'{prefix}Part{j:02d}';units.append(mod)
        text=[v for _,group,_,_ in allgroups[i:i+5] for v in group]
        dest.joinpath(mod+'.lean').write_text(lean(mod,[prefix+'Data'],ns,text))
    def combine(name,gs,pred):
        lo=gs[0][2];hi=gs[-1][3]
        us=[f'theorem {name} (r : Nat) (hl : {lo}≤r) (hu : r<{hi}) : {pred} r = true := by']
        for nm,_,l,h in gs[:-1]:
            us+= [f'  by_cases stop{l} : r < {h}',f'  · exact {nm} r (by omega) stop{l}']
        us.append(f'  exact {gs[-1][0]} r (by omega) hu')
        return '\n'.join(us)
    final=[combine('everyWide',wide,'wideTest'),combine('everySmall',tiny,'smallTest')]
    final.append(f'''theorem all_inputs (n : Nat) (lower : {threshold}≤n) : HasFamily n {k} := by
  by_cases big : {H+3}≤n
  · let r := n%{M}
    have hr : r < {M} := Nat.mod_lt _ (by decide)
    have both := Bool.and_eq_true_iff.mp (everyWide r (Nat.zero_le _) hr)
    apply hasFamily_of_wheel (of_decide_eq_true both.1) big (by decide : 2 ∣ {M})
      (show n ≡ r [MOD {M}] by simp [r,Nat.ModEq])
    intro x hx
    exact pool_sound x (of_decide_eq_true (List.all_eq_true.mp both.2 x hx))
  · have both := Bool.and_eq_true_iff.mp (everySmall n lower (by omega))
    apply hasFamily_of_small (of_decide_eq_true both.1)
    intro x hx
    exact pool_sound x (of_decide_eq_true (List.all_eq_true.mp both.2 x hx))''')
    dest.joinpath(prefix+'Exact.lean').write_text(lean(prefix+'Exact',units,ns,final,['all_inputs']))
if __name__=='__main__':
    a=ArgumentParser(description=__doc__)
    a.add_argument('certificate',type=Path);a.add_argument('prefix',type=Path);a.add_argument('output',type=Path)
    a=a.parse_args();emit(a.certificate,a.prefix,a.output)
