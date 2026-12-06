function factors(n) {
  const ds=[];
  for(let d=2; d*d<=n; d+=(d===2?1:2))while(n%d===0){ds.push(d);n/=d;}
  if(n>1)ds.push(n);
  return ds;
}
function residue(g,e,p) {
  let x=1n,b=BigInt(g),n=BigInt(e),m=BigInt(p);
  while(n){if(n&1n)x=x*b%m;b=b*b%m;n>>=1n}
  return Number(x);
}
function evidence() {
  const blocks=[[17,94085424,307],[19,590237532,229]];
  const primes=new Map(),samples={}; const need=p=>{
    if(primes.has(p))return;
    const fs=factors(p-1);
    for(const q of fs)need(q);
    const uniq=[...new Set(fs)];
    let a=1;
    if(p>2){for(a=2; a<p; a++)if(residue(a,p-1,p)===1&&uniq.every(q=>residue(a,(p-1)/q,p)!==1))break;}
    if(a===p)throw Error("no Lucas witness");
    primes.set(p,{p,a,factors:fs,powers:uniq.map(q=>({q,e:(p-1)/q,r:residue(a,(p-1)/q,p)}))});
  };
  for(const [k,base,size] of blocks){
    const xs=[];
    for(let t=1;t<=size;t++){
      const n=base+t,ds=factors(n),prime=ds.length===1;
      if(prime)need(n);
      xs.push(prime?{n,prime:true}:{n,divisor:ds[0],other:n/ds[0]});
    }
    if(xs.filter(x=>x.prime).length!==16)throw Error("interval total");
    samples[k]={base,size,rows:xs};
  }
  return {primes:[...primes.values()],samples};
}
function primeText(c) {
  if(c.p===2)return "private theorem prime2 : Nat.Prime 2 := Nat.prime_two\n";
  const p=c.p,a=c.a,lines=["private theorem prime"+p+" : Nat.Prime "+p+" := by"];
  for(const {q,e,r} of c.powers){
    lines.push("  have h"+q+" : (("+a+" : ℕ) : ZMod "+p+") ^ (("+p+"-1)/"+q+") ≠ 1 := by");
    lines.push("    rw [power_value "+p+" "+a+" (("+p+"-1)/"+q+") "+r+" (by decide) (by decide)] <;> decide");
  }
  const chain=c.factors.reduceRight((s,q)=>"(.mul prime"+q+" h"+q+" "+s+")",".one");
  lines.push("  exact lucas_checked "+p+" "+a+" (power_value "+p+" "+a+" ("+p+"-1) 1 (by decide) (by decide))");
  lines.push("    "+chain+"\n");
  return lines.join("\n");
}
function intervalText(k,{base,size,rows}) {
  let lines=["private theorem rank"+k+"_0 : additionalPrimes "+base+" 0 = 0 := rfl"],count=0;
  for(const [i,row] of rows.entries()){
    if(row.prime)count++;
    const prev="rank"+k+"_"+i,n=i+1;
    const status=row.prime?"prime"+row.n:"(Nat.not_prime_of_mul_eq (a := "+row.divisor+") (b := "+row.other+") (by decide) (by decide) (by decide))";
    lines.push("private theorem rank"+k+"_"+n+" : additionalPrimes "+base+" "+n+" = "+count+" :=");
    lines.push("  "+(row.prime?"increment_prime ":"increment_composite ")+prev+" "+status);
  }
  lines.push("\ntheorem interval"+k+" : additionalPrimes "+base+" "+size+" = 16 := rank"+k+"_"+size+"\n");
  return lines.join("\n");
}
const fs=require("node:fs"),path=require("node:path");
const e=evidence();
const generated=e.primes.map(primeText).join("\n")+"\n"+Object.entries(e.samples).map(([k,s])=>intervalText(k,s)).join("\n");
const f=fs.readFileSync(path.resolve(__dirname,"TerminalIntervals.lean"),"utf8");
const a=f.indexOf("private theorem prime2 :"),b=f.indexOf("theorem terminal17");
if(a<0||b<=a||f.slice(a,b)!==generated+"\n")throw Error("certificate reproduction failed");
console.log(JSON.stringify({prime_proofs:e.primes.length,modular_nonunit_witnesses:e.primes.reduce((s,p)=>s+p.powers.length,0),intervals:Object.fromEntries(Object.entries(e.samples).map(([k,s])=>[k,{checked:s.rows.length,prime:s.rows.filter(x=>x.prime).length}]))}));
