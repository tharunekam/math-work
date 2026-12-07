import json,sys,math
from pathlib import Path
N=int(sys.argv[1]);src=Path(sys.argv[2]);rows=[r for r in json.loads(src.read_text()) if r['s']<=N];size=4096;G=math.ceil(N/size);out=['import PrimeIndex']+[f'import PrefixBlock{g:02}' for g in range(G)]+['namespace A257926Finite.Subset'+str(N),'open OMA.S_oeis_a257926','set_option maxHeartbeats 0','set_option maxRecDepth 32768','private theorem b0 : Nat.count Nat.Prime 0 = 0 := rfl']
def rankat(g):
 return int(__import__('re').search(r'theorem checked \(base : Nat.count Nat.Prime \d+ = (\d+)\)',Path(f'PrefixBlock{g:02}.lean').read_text())[1])
for g in range(1,G):
 out.append(f'private theorem b{g} : Nat.count Nat.Prime {g*size} = {rankat(g)} := PrefixBlock{g-1:02}.checked b{g-1} {size} (by decide)')
ranks={};pairs=[('p','i'),('q','j'),('s','k')]
for r in rows:
 for p,j in pairs:ranks[r[p]]=r[j]*r['n']
for p,idx in sorted(ranks.items()):
 g=min(p//size,G-1);j=p-size*g
 out.extend([f'private theorem p{p} : prime {idx} = {p} := by',f'  apply prime_at_of_count (index := {idx}) (p := {p}) (by norm_num1)',f'  have h : PrefixBlock{g:02}.value {j} = {idx}-1 := by decide +kernel',f'  exact (PrefixBlock{g:02}.checked b{g} {j} (by decide)).trans h'])
out.append('def Holds (n : ℕ) := ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k*n)+2 = prime (i*n)*prime (j*n)')
for r in rows:
 n,k,i,j,p,q,s=[r[a] for a in ('n','k','i','j','p','q','s')]
 out+= [f'private theorem case{n} : Holds {n} := by',f'  refine ⟨{k},{i},{j},by decide,by decide,by decide,?_⟩',f'  change prime {k*n}+2 = prime {i*n}*prime {j*n}',f'  exact (congrArg (fun z : ℕ => z+2) p{s}).trans ((by decide : {s}+2 = {p}*{q}).trans (congrArg₂ Nat.mul p{p} p{q}).symm)']
out+=['def inputs : List ℕ := ['+', '.join(str(r['n']) for r in rows)+']','theorem every (n : ℕ) (hn : n ∈ inputs) : Holds n := by','  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at hn','  rcases hn with '+' | '.join('h' for r in rows)]
out.extend(f'  · subst n; exact case{r["n"]}' for r in rows)
out.extend([f'end A257926Finite.Subset{N}']);Path(f'VerifiedCases{N}.lean').write_text('\n'.join(out)+'\n')
print(N,len(rows),len(ranks),[r['n'] for r in rows],flush=True)
