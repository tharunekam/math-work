#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const [repo,output]=process.argv.slice(2);
if(!repo||!output)throw Error("Usage: node render_parent.cjs <math-work repository> <output.lean>");
const hash=s=>crypto.createHash("sha256").update(s).digest("hex");
const inputs=require("./inputs.json"),load=k=>{const v=inputs.find(i=>i.key===k);const buf=fs.readFileSync(path.join(repo,v.path));if(hash(buf)!==v.sha256)throw Error("input "+k);return buf.toString("utf8");};
const source=load("fullscope-0"),leaf=load("divisor-source"),settings=require("./divisor-selection.json");
const bytes=fs.readFileSync(path.join(__dirname,"additional-proper-divisors.tsv"));
if(hash(bytes)!=="6e8c7aaf7077bc52194ae4fd7676440aabb98b1826c44049c0f273477f3ec9e9")throw Error("factor file changed");
const factors=bytes.toString("utf8").trim().split("\n").slice(1).map(q=>q.split("\t").map(BigInt));
const bins=leaf.match(/private def w47FactorBins : Array ℕ := #\[([\s\S]*?)\]/)[1].split(",").map(v=>BigInt(v.trim()));
const prim=BigInt(source.match(/private def PRIM : ℕ :=\s*(\d+)/)[1]);
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a;};
for(const [q,d] of factors){if(!(1n<d&&d<q&&q%d===0n))throw Error("invalid divisor");const i=Number(q%251n);bins[i]*=d/gcd(bins[i],d);}
for(let i=0;i<251;i++){let d;while((d=gcd(prim,bins[i]))>1n)bins[i]/=d;}
const primes=[2];for(let i=3;i<=20000;i+=2)if(primes.every(p=>p*p>i||i%p!==0))primes.push(i);
const scored=primes.map(p=>{const span=bins.filter(v=>v%BigInt(p)===0n).length;return {p,score:Math.max(0,span-1)*Math.log2(p)};}).sort((a,b)=>b.score-a.score||a.p-b.p);
const selected=scored.slice(0,200).map(v=>v.p),pool=selected.reduce((v,p)=>v*BigInt(p),1n);
for(let i=0;i<251;i++){let d;while((d=gcd(pool,bins[i]))>1n)bins[i]/=d;}
const prims=source.match(/private def primList : List ℕ :=\s*\[([^\]]*)\]/)[1].split(",").map(v=>v.trim());
function covers(pool,primeList,boundary,other) {
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const qs=boundary.map(([q,v])=>[BigInt(q),v]);const candidates=Array.from(new Set([...pool,...primeList,...other.map(p=>p[1])].map(BigInt))).filter(d=>d>1n);
 const data=candidates.map(d=>qs.map(([q])=>gcd(d,q)));
 let remain=qs.map((_,i)=>i),products=[];const domains=[];
 while(remain.length){
   let acc=remain.map(()=>1n),picked=[],used=new Set(),current=0;
   for(;;){
     let best=-1,bestScore=0,bestNext;
     for(let j=0;j<candidates.length;j++){if(used.has(j))continue;const d=candidates[j];let delta=0;
       for(let t=0;t<remain.length;t++){const i=remain[t],f=data[j][i];if(f===1n)continue;const q=qs[i][0],g=acc[t],u=g*gcd(q/g,d);
         if(g===1n&&1n<u&&u<q)delta++;if(1n<g&&g<q&&u===q)delta--;}
       const score=delta/Math.sqrt(d.toString(2).length);if(score>bestScore){bestScore=score;best=j;}
     }
     if(best<0)break;const d=candidates[best];used.add(best);picked.push(d);
     acc=acc.map((g,t)=>g*gcd(qs[remain[t]][0]/g,d));
   }
   const product=picked.reduce((a,b)=>a*b,1n),left=[];
   for(const i of remain){const q=qs[i][0],g=gcd(q,product);if(!(1n<g&&g<q))left.push(i);}
   if(left.length===remain.length)throw Error("divisor filters cannot separate "+qs[remain[0]][0]);
   domains.push({input:remain.length,covered:remain.length-left.length,count:picked.length,bits:product.toString(2).length});products.push(String(product));remain=left;
 }
 return {products,domains};
}
function renderParent(input, plan, guards, fallback) {
 const bits=v=>"0x"+BigInt(v).toString(16);
 const array=a=>{const b=[];for(let i=0;i<a.length;i+=8)b.push("  "+a.slice(i,i+8).map(bits).join(","));return "#[\n"+b.join(",\n")+"]";};
 const between=(src,a,b,value)=>{const i=src.indexOf(a),j=src.indexOf(b,i+1);if(i<0||j<0||src.indexOf(a,i+1)>=0)throw Error("nonunique replacement "+a);return src.slice(0,i)+value+src.slice(j);};
 const prim=BigInt(input.match(/private def PRIM : ℕ :=\s*(\d+)/)[1]);
 const values=guards.map(a=>"Nat.beq q "+a[0]);
 const excluded=values.length?values.reduceRight((r,v)=>r?"or ("+v+") ("+r+")":v,""):"false";
 const tail=fallback.products.map(x=>"hasProper q (Nat.gcd q "+bits(x)+")").reduceRight((r,v)=>r?"or ("+v+") ("+r+")":v,"");
 if(fallback.products.length!==3)throw Error("expected three independently constructed comparison products");
 const block="/- Candidate bins guide the search. Each accepted composite has an actual proper gcd. -/\n"+
 "private def w47FactorBins : Array ℕ := "+array(plan.bins)+"\n\n"+
 "private def hasProper (q g : ℕ) : Bool := and (Nat.blt 1 g) (Nat.blt g q)\n\n"+
 "private def parentRetained (q : ℕ) : Bool := "+excluded+"\n\n"+
 "private def w47Residual (q : ℕ) : Bool :=\n"+
 "  let g := Nat.gcd q "+bits(prim*BigInt(plan.pool))+"\n"+
 "  let h := Nat.gcd q ((w47FactorBins[q % 251]?).getD 1)\n"+
 "  and (not (parentRetained q))\n"+
 "    (or (hasProper q g) (or (hasProper q h)\n"+
 "      (and (or (Nat.beq g q) (Nat.beq h q))\n"+
 "        ("+tail+"))))\n\n";
 const proof="private lemma hasProper_gcd_sound {q d : ℕ} (h : hasProper q (Nat.gcd q d) = true) : ¬ q.Prime := by\n"+
 "  simp only [hasProper, Bool.and_eq_true] at h\n"+
 "  have lo : 1 < Nat.gcd q d := (nblt_t _ _).mp h.1\n"+
 "  have hi : Nat.gcd q d < q := (nblt_t _ _).mp h.2\n"+
 "  intro hp\n"+
 "  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left q d) with h | h <;> omega\n\n"+
 "private lemma not_prime_of_w47Residual {q : ℕ} (h : w47Residual q = true) : ¬ q.Prime := by\n"+
 "  simp only [w47Residual, Bool.and_eq_true, Bool.or_eq_true] at h\n"+
 "  rcases h.2 with first | remaining\n"+
 "  · exact hasProper_gcd_sound first\n"+
 "  rcases remaining with second | last\n"+
 "  · exact hasProper_gcd_sound second\n"+
 "  rcases last.2 with h | h | h <;> exact hasProper_gcd_sound h\n\n";
 let result=between(input,"/- Empirical hints only.","private def isComp (q",block);
 result=between(result,"private lemma not_prime_of_w47Residual","private lemma not_prime_of_isComp ",proof);
 result=between(result,"private def primList :","private def P100 :","");
 result=between(result,"private def powMod (m :","private def smallComp (q :","");
 result=between(result,"private lemma prim_eq :","private lemma bound128_pow2 :","");
 result=between(result,"private lemma not_prime_of_isCompSlow","private lemma compositeDivisor","");
 if(/\b(?:powMod|primList|w47BloomA|w47BloomB|isCompSlow|w47Bit)\b/.test(result))throw Error("incomplete retirement of unreferenced computation");
 const end="namespace MathFleet.W114.ZeroThree.Branch61Compact";
 if(input.slice(input.indexOf(end))!==result.slice(result.indexOf(end)))throw Error("changed an actual certificate or target");
 return result;
}
const fallback=covers(selected,prims,settings.missing,settings.local);
const result=renderParent(source,{bins:bins.map(String),pool:String(pool)},settings.preserve,fallback);
if(Buffer.byteLength(result)!==514137||hash(result)!=="3e1d2fbcdb2e4716396be2d477fe6c396968b6696b91e56c5b6e49a76a9d16b0")throw Error("target reconstruction differs");
fs.writeFileSync(output,result);
