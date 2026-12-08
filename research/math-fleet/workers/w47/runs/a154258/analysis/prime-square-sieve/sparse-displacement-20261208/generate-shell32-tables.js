"use strict";
const {replayShell}=require("./replay-complete-H2-shell.js");

function emitTables(plan,emit){
  const groups=plan.groups, m=BigInt(plan.root.m);
  const replay=replayShell(plan.root,groups,new Set(groups.map(g=>g.p)),true);
  const byOffset=new Map(replay.witnesses.map(([u,i,j,s,t,slot])=>[u,[slot,s,t]]));
  let f=[0n,1n];while(f.at(-1)<=m*m*2n)f.push(f.at(-1)+f.at(-2));
  const I=f.findIndex(v=>v>2n*m),J=f.findIndex(v=>v*v>2n*m);
  const U=1+Math.max(I,J,...replay.witnesses.map(w=>Math.max(w[3],w[4])));
  if(I!==355||J!==179||U!==702||groups.length!==1433)throw Error("rectangle shape");
  const opts="set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n";
  const ns="A154258.Shell32Table";
  let numbers="import FiniteShell\n\n"+opts+"\nnamespace "+ns+"\n\n";
  numbers+="def root : ℕ := "+m+"\n";
  numbers+="def fibValues : Array ℕ := #["+f.slice(0,U).join(",")+"]\n";
  numbers+="def f (k : ℕ) : ℕ := (fibValues[k]?).getD 0\n";
  numbers+="def primeValues : Array ℕ := #["+groups.map(g=>g.p).join(",")+"]\n";
  numbers+="def p (k : ℕ) : ℕ := (primeValues[k%1433]?).getD 2\n\n";
  numbers+="private theorem recurrence : ∀ k : Fin 700, f (k.val+2)=f k.val+f (k.val+1) := by decide +kernel\n";
  numbers+="theorem correct_fibonacci : ∀ k : ℕ, k<702 → f k=Nat.fib k := by\n";
  numbers+="  apply A154258.FiniteShell.recover_fib_table 702 f (by decide) (by decide)\n";
  numbers+="  intro k hk\n  exact recurrence ⟨k,by omega⟩\n\nend "+ns+"\n";
  emit("Shell32Numbers.lean",numbers);
  const names=[];let pairs=0;
  for(let i=0;i<I;i++){
    const n="Shell32Row"+String(i).padStart(3,"0");names.push(n);
    let entries=[];
    for(let j=0;j<J;j++){
      const u=f[i]+f[j]*f[j], eligible=i>1&&j>1&&((f[i]|f[j])&1n)!==0n&&u<=2n*m;
      let v=[0,0,0];
      if(eligible){
         v=byOffset.get(String(u));if(!v)throw Error("missing row "+i+"/"+j);
         const [idx,s,t]=v,prime=BigInt(groups[idx].p);
         if(f[s]+f[t]*f[t]+prime!==m*m+u)throw Error("incorrect translation");
         pairs++;
      }
      entries.push("⟨"+v.join(",")+"⟩");
    }
    let t="import Shell32Numbers\n\n"+opts+"\nnamespace "+ns+"."+n+"\n\nopen A154258.FiniteShell\n";
    t+="private def cells : Array Witness := #["+entries.join(",")+"]\n";
    t+="def atIndex (j : ℕ) : Witness := (cells[j]?).getD default\n";
    t+="theorem checked : ∀ j : Fin 179, RowCheck root 702 f p "+i+" j.val (atIndex j.val) := by decide +kernel\n";
    t+="\nend "+ns+"."+n+"\n";emit(n+".lean",t);
  }
  let body=names.map(n=>"import "+n).join("\n")+"\n\n"+opts+"\nnamespace "+ns+"\n\nopen A154258.FiniteShell\n";
  body+="theorem cover : ∀ i : Fin 355, ∀ j : Fin 179, ∃ w : Witness, RowCheck root 702 f p i.val j.val w := by\n  intro i\n  fin_cases i\n";
  for(const n of names)body+="  · intro j\n    exact ⟨"+n+".atIndex j.val,"+n+".checked j⟩\n";
  body+="\ntheorem all_inputs_of_primes (primes : ∀ k, (p k).Prime) (n i j : ℕ)\n    (cap : n < (root+1)^2) (hi : 1 < i) (hj : 1 < j)\n    (eligible : Odd (Nat.fib i) ∨ Odd (Nat.fib j))\n    (sum : root^2+Nat.fib i+(Nat.fib j)^2=n) : Survives root n :=\n  complete_shell (I:=355) (J:=179) (U:=702) (f:=f) (p:=p) (by decide) (by decide)\n    (by decide +kernel) (by decide +kernel) correct_fibonacci primes cover n i j cap hi hj eligible sum\n\nend "+ns+"\n";
  emit("Shell32Arithmetic.lean",body);
  if(pairs!==55514)throw Error("bad admissible pair count");
  return {indices:[I,J],fibonacci_values:U,pairs,offsets:byOffset.size,modules:names.length+2};
}

function emitFinal(plan,infos,emit){
  const ns="A154258.Shell32Table";
  if(infos.length!==1433||infos.some((x,i)=>x.index!==i||x.prime!==plan.groups[i].p))throw Error("incorrect palette");
  let s="import Shell32Arithmetic\nimport CertifiedProthRoots\n"+infos.map(v=>"import "+v.finalModule).join("\n")+"\n\n";
  s+="set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\nnamespace "+ns+"\n\n";
  s+="private def proved : Array {v : ℕ // v.Prime} := #[\n"+infos.map(z=>"  ⟨"+z.prime+","+z.finalTheorem+"⟩").join(",\n")+"\n]\n";
  s+="private def entry (k : ℕ) : {v : ℕ // v.Prime} := (proved[k]?).getD ⟨2,Nat.prime_two⟩\n";
  s+="private theorem equals : ∀ k : Fin 1433, p k.val = (entry k.val).val := by decide +kernel\n";
  s+="theorem palette_is_prime (k : ℕ) : (p k).Prime := by\n";
  s+="  have h := equals ⟨k%1433,by omega⟩\n  change p (k%1433) = (entry (k%1433)).val at h\n";
  s+="  have eq : p k = p (k%1433) := by simp [p]\n  rw [eq,h]\n  exact (entry (k%1433)).property\n\n";
  s+="theorem entire_prime_square_shell : Nat.Prime root ∧ ∀ n i j : ℕ, n < (root+1)^2 → 1 < i → 1 < j →\n    (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) → root^2+Nat.fib i+(Nat.fib j)^2=n → A154258.FiniteShell.Survives root n :=\n";
  s+="  ⟨A154258.CertifiedProth.obstruction_root_32_prime,all_inputs_of_primes palette_is_prime⟩\n\nend "+ns+"\n";
  emit("Shell32Verified.lean",s);
}

module.exports = {emitTables, emitFinal};
