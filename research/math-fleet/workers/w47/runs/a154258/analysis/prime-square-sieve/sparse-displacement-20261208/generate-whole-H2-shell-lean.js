"use strict";
const fs=require("node:fs"),path=require("node:path");
const {replayShell}=require("./replay-complete-H2-shell.js");
const {generate}=require("../../../six-spoke-shearer/reconstructed-inputs/affine-primality/generate-lean-links.js");

function read(f){return JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));}
function blocks(f){return fs.readdirSync(path.join(__dirname,f)).filter(s=>s.endsWith(".json")).sort().flatMap(n=>read(f+"/"+n));}
function emitTables(plan,emit){
  const groups=plan.groups, m=BigInt(plan.root.m);
  const replay=replayShell(plan.root,groups,new Set(groups.map(g=>g.p)),true);
  const byOffset=new Map(replay.witnesses.map(([u,i,j,s,t,slot])=>[u,[slot,s,t]]));
  let f=[0n,1n];while(f.at(-1)<=m*m*2n)f.push(f.at(-1)+f.at(-2));
  const I=f.findIndex(v=>v>2n*m),J=f.findIndex(v=>v*v>2n*m);
  const U=1+Math.max(I,J,...replay.witnesses.map(w=>Math.max(w[3],w[4])));
  if(I!==195||J!==98||U!==375||groups.length!==650)throw Error("rectangle shape");
  const opts="set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n";
  const ns="A154258.Shell16Table";
  let numbers="import FiniteShell\n\n"+opts+"\nnamespace "+ns+"\n\n";
  numbers+="def root : ℕ := "+m+"\n";
  numbers+="def fibValues : Array ℕ := #["+f.slice(0,U).join(",")+"]\n";
  numbers+="def f (k : ℕ) : ℕ := (fibValues[k]?).getD 0\n";
  numbers+="def primeValues : Array ℕ := #["+groups.map(g=>g.p).join(",")+"]\n";
  numbers+="def p (k : ℕ) : ℕ := (primeValues[k%650]?).getD 2\n\n";
  numbers+="private theorem recurrence : ∀ k : Fin 373, f (k.val+2)=f k.val+f (k.val+1) := by decide +kernel\n";
  numbers+="theorem correct_fibonacci : ∀ k : ℕ, k<375 → f k=Nat.fib k := by\n";
  numbers+="  apply A154258.FiniteShell.recover_fib_table 375 f (by decide) (by decide)\n";
  numbers+="  intro k hk\n  exact recurrence ⟨k,by omega⟩\n\nend "+ns+"\n";
  emit("Shell16Numbers.lean",numbers);
  const names=[];let pairs=0;
  for(let i=0;i<I;i++){
    const n="Shell16Row"+String(i).padStart(3,"0");names.push(n);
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
    let t="import Shell16Numbers\n\n"+opts+"\nnamespace "+ns+"."+n+"\n\nopen A154258.FiniteShell\n";
    t+="private def cells : Array Witness := #["+entries.join(",")+"]\n";
    t+="def atIndex (j : ℕ) : Witness := (cells[j]?).getD default\n";
    t+="theorem checked : ∀ j : Fin 98, RowCheck root 375 f p "+i+" j.val (atIndex j.val) := by decide +kernel\n";
    t+="\nend "+ns+"."+n+"\n";emit(n+".lean",t);
  }
  let body=names.map(n=>"import "+n).join("\n")+"\n\n"+opts+"\nnamespace "+ns+"\n\nopen A154258.FiniteShell\n";
  body+="theorem cover : ∀ i : Fin 195, ∀ j : Fin 98, ∃ w : Witness, RowCheck root 375 f p i.val j.val w := by\n  intro i\n  fin_cases i\n";
  for(const n of names)body+="  · intro j\n    exact ⟨"+n+".atIndex j.val,"+n+".checked j⟩\n";
  body+="\ntheorem all_inputs_of_primes (primes : ∀ k, (p k).Prime) (n i j : ℕ)\n    (cap : n < (root+1)^2) (hi : 1 < i) (hj : 1 < j)\n    (eligible : Odd (Nat.fib i) ∨ Odd (Nat.fib j))\n    (sum : root^2+Nat.fib i+(Nat.fib j)^2=n) : Survives root n :=\n  complete_shell (I:=195) (J:=98) (U:=375) (f:=f) (p:=p) (by decide) (by decide)\n    (by decide +kernel) (by decide +kernel) correct_fibonacci primes cover n i j cap hi hj eligible sum\n\nend "+ns+"\n";
  emit("Shell16Arithmetic.lean",body);
  if(pairs!==16478)throw Error("bad admissible pair count");
  return {indices:[I,J],fibonacci_values:U,pairs,offsets:byOffset.size,modules:names.length+2};
}

function elementaryRows(){
  const prior=new Map();
  for(const z of blocks("complete-shell-B16-independent")){
    const pre=[];for(const l of z.certificate.links){
      if((BigInt(l.q)-1n)**2n<=4n*BigInt(l.n))break;pre.push(l);
    }prior.set(z.index,pre);
  }
  const first=read("strong-elliptic-competitors-B16.json");
  const rows=new Map(first.map(c=>[c.index,c]));
  for(const obj of blocks("complete-shell-B16-elementary"))for(const z of obj.rows){
    const prefix=prior.get(z.index)||[];
    if(rows.has(z.index)||prefix.length!==z.retained_prefix||(prefix.at(-1)?.q||z.root)!==z.extended_from)throw Error("continuation mismatch "+z.index);
    const links=[...prefix,...z.tail];
    if(links.length!==z.full_links||BigInt(z.leaf)>=200000n)throw Error("link count or leaf size");
    rows.set(z.index,{index:z.index,prime:z.root,leaf:z.leaf,links});
  }
  return rows;
}

function emitPrimeModule(row,emit){return generate(row,emit,"Shell16Prime"+String(row.index).padStart(3,"0"));}

function emitFinal(plan,infos,emit){
  const ns="A154258.Shell16Table";
  if(infos.length!==650||infos.some((x,i)=>x.index!==i||x.prime!==plan.groups[i].p))throw Error("incorrect palette");
  let s="import Shell16Arithmetic\nimport CertifiedProthRoots\n"+infos.map(v=>"import "+v.finalModule).join("\n")+"\n\n";
  s+="set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\nnamespace "+ns+"\n\n";
  s+="private def proved : Array {v : ℕ // v.Prime} := #[\n"+infos.map(z=>"  ⟨"+z.prime+","+z.finalTheorem+"⟩").join(",\n")+"\n]\n";
  s+="private def entry (k : ℕ) : {v : ℕ // v.Prime} := (proved[k]?).getD ⟨2,Nat.prime_two⟩\n";
  s+="private theorem equals : ∀ k : Fin 650, p k.val = (entry k.val).val := by decide +kernel\n";
  s+="theorem palette_is_prime (k : ℕ) : (p k).Prime := by\n";
  s+="  have h := equals ⟨k%650,by omega⟩\n  change p (k%650) = (entry (k%650)).val at h\n";
  s+="  have eq : p k = p (k%650) := by simp [p]\n  rw [eq,h]\n  exact (entry (k%650)).property\n\n";
  s+="theorem entire_prime_square_shell : Nat.Prime root ∧ ∀ n i j : ℕ, n < (root+1)^2 → 1 < i → 1 < j →\n    (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) → root^2+Nat.fib i+(Nat.fib j)^2=n → A154258.FiniteShell.Survives root n :=\n";
  s+="  ⟨A154258.CertifiedProth.obstruction_root_16_prime,all_inputs_of_primes palette_is_prime⟩\n\nend "+ns+"\n";
  emit("Shell16Verified.lean",s);
}
module.exports={emitTables,elementaryRows,emitPrimeModule,emitFinal};

function generateStage(mode, number, dest) {
  fs.mkdirSync(dest,{recursive:true});
  const emit=(name,s)=>fs.writeFileSync(path.join(dest,name),s);
  const plan=read("complete-prime-square-B16-candidates.json"), certs=elementaryRows();
  if(certs.size!==650||plan.groups.length!==650)throw Error("incomplete inputs");
  const ids=[...certs.keys()].sort((a,b)=>a-b);
  if(ids.some((k,i)=>k!==i||certs.get(i).prime!==plan.groups[i].p))throw Error("certificate index");
  const info=emitTables(plan,(name,s)=>{
    const n=/^Shell16Row(\d+)\.lean$/.exec(name);
    if((mode==="pilot"&&(name==="Shell16Numbers.lean"||n&&[0,2,80,194].includes(Number(n[1]))))||
       (mode==="row"&&n&&Math.floor(Number(n[1])/20)===number)||
       (mode==="final"&&name==="Shell16Arithmetic.lean"))emit(name,s);
  });
  const metas=[];
  for(const k of ids){
    const root=certs.get(k),prefix="Shell16Prime"+String(k).padStart(3,"0");
    const theoremName=root.links.length?"step"+String(root.links.length).padStart(3,"0"):"leaf";
    metas.push({index:k,prime:root.prime,finalModule:prefix+"Checked",finalTheorem:"A154258."+prefix+"."+theoremName});
    if((mode==="prime"&&Math.floor(k/25)===number)||(mode==="pilot"&&k===0)){
      let body="import ElementaryECReplay\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n";
      const v=emitPrimeModule(root,(_name,s)=>{
        const start=s.indexOf("namespace A154258.");if(start<0)throw Error("missing namespace");
        body+=s.slice(start)+"\n";
      });
      if(v.finalTheorem!==metas.at(-1).finalTheorem)throw Error("export mismatch");
      emit(prefix+"Checked.lean",body);
    }
  }
  if(mode==="final")emitFinal(plan,metas,emit);
  fs.writeFileSync(path.join(dest,"stage.json"),JSON.stringify({mode,number,...info,
    primes:certs.size,curve_links:[...certs.values()].reduce((sum,r)=>sum+r.links.length,0)},null,2)+"\n");
}
if(require.main===module)generateStage(process.argv[2],Number(process.argv[3]),process.argv[4]);
