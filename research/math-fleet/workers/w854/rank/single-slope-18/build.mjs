/** A fixed-prime, fixed-width rank proof for slope 18, specialized from the
 * stock-accepted slopes 16/17 source. Numerical rows are checked independently
 * against an odd Eratosthenes sieve before any Lean text is generated. */
export function buildSingleSlope(green, raw) {
  const rows=raw.rows["18"], width=262144;
  if(rows.length!==234 || rows.at(-1).next!==13035617) throw Error("trajectory mismatch");
  const blocks=Math.ceil(Math.floor(rows.at(-1).argument/2)/width);
  const oddSlots=blocks*width, last=2*oddSlots-1, cut=Math.floor(Math.sqrt(last))+2;
  // Odd index j represents 2*j+1. One has its own composite bit.
  const composite=new Uint32Array(Math.ceil(oddSlots/32));
  composite[0]=1;
  for(let p=3;p*p<=last;p+=2) {
    let i=(p-1)>>1;
    if(composite[i>>>5]&(1<<(i&31))) continue;
    for(let j=(p*p-1)/2;j<oddSlots;j+=p) composite[j>>>5]|=1<<(j&31);
  }
  const primes=[2];
  for(let p=3;p<cut;p+=2) {
    const i=(p-1)>>1;
    if(!(composite[i>>>5]&(1<<(i&31)))) primes.push(p);
  }
  const hit=new Map(rows.map(r=>[Math.floor(r.argument/2),r.rank]));
  const per=Array.from({length:blocks},()=>new Map());
  let oddPrimes=0;
  function pop(x) {
    x-= (x>>>1)&0x55555555;
    x=(x&0x33333333)+((x>>>2)&0x33333333);
    return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;
  }
  const cuts=[...new Set([...hit.keys(),...Array.from({length:blocks},(_,j)=>(j+1)*width)])].sort((a,b)=>a-b);
  let pos=0, tick=0;
  for(const end of cuts) {
    while(pos<end&&(pos&31)!==0) {
      if(!(composite[pos>>>5]&(1<<(pos&31)))) oddPrimes++;
      pos++;
    }
    while(pos+32<=end) {oddPrimes+=32-pop(composite[pos>>>5]);pos+=32;}
    while(pos<end) {if(!(composite[pos>>>5]&(1<<(pos&31))))oddPrimes++;pos++;}
    const pi=1+oddPrimes;
    if(hit.has(end)&&hit.get(end)!==pi) throw Error("bad strict rank at "+end);
    const i=Math.floor((end-1)/width);
    per[i].set(end-i*width,pi-primes.length+1);
    tick++;
  }
  const marker="namespace W854.SmallRanks", start=green.indexOf(marker);
  const donor=green.slice(start,green.indexOf("theorem boundary0 :",start));
  const endZero=green.indexOf("\n",green.indexOf(":= by simp [Fc]",start));
  if(start<0||endZero<0||!donor.includes("theorem primesTable_eq"))throw Error("green header changed");
  let header=green.slice(0,start);
  header=header.replace(/The exact 352 strict prime ranks[\s\S]*?Khai-Hoan Nguyen-Dang to Zhi-Wei Sun's conjecture\./,
    "The exact 234 strict prime ranks below prove the registered slope-18 bound. The segmented sieve and popcount are due to @tushargupta-hy. The computation specializes @tharunekam's checked slopes 16/17 proof for @Wrosoly's reduction of the counterexample of Khai-Hoan Nguyen-Dang.");
  header=header.replace(/\/-!\n# Verified odd-sieve rank table for the first two forward slopes[\s\S]*?-\/\n\n$/,"");
  const shared=green.slice(start,endZero).replace(/\b9700\b/g,String(cut-1)).replace(/\b9701\b/g,String(cut))
    .replace(/\b1197\b/g,String(primes.length)).replace(/def primesTable : List ℕ := \[[^\n]+\]/,
      "def primesTable : List ℕ := ["+primes.join(",")+"]").replaceAll("W854.SmallRanks","W854.SingleRank18");
  const opt="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n", body=[header,shared];
  let base=0;
  for(let i=0;i<blocks;i++) {
    const row=[...per[i]],q="q"+i, ok="ok"+i, check="Checked "+(i*width)+" "+base+" "+q;
    body.push(opt+"def "+q+" : List (ℕ × ℕ) := ["+row.map(([t,v])=>"("+t+","+v+")").join(",")+"]");
    body.push(opt+"private noncomputable def sealed"+i+" : PLift ("+check+") := ⟨by decide +kernel⟩");
    body.push(opt+"theorem "+ok+" : "+check+" := sealed"+i+".down");
    base=per[i].get(width);
    body.push(opt+"theorem boundary"+(i+1)+" : Fc "+cut+" "+((i+1)*width)+" = "+base+" := boundary boundary"+i+" "+ok);
  }
  for(const r of rows) {
    const end=Math.floor(r.argument/2),i=Math.floor((end-1)/width),t=end-i*width,v=per[i].get(t);
    body.push(opt+"theorem rank"+r.iteration+" : Nat.primeCounting' "+r.argument+" = "+r.rank+" := point "+t+" "+v+" boundary"+i+" ok"+i);
  }
  body.push("open W854.Forward",opt+"def values18 : List ℕ := ["+rows.map(r=>r.next).join(",")+"]",
    opt+"def ranks18 : List (ℕ × ℕ) := ["+rows.map(r=>"("+r.argument+","+r.rank+")").join(",")+"]",
    opt+"theorem checked18 : AllRanks ranks18 :=\n  ⟨"+rows.map(r=>"rank"+r.iteration+".ge").join(", ")+", trivial⟩",
    opt+"theorem slope18 : 13035617 ≤ (step 18)^[850] 1 :=\n  certifiedRanks values18 ranks18 (by decide +kernel) (by decide +kernel)\n    (by decide +kernel) (by decide +kernel) (allRanks_sound checked18)",
    "end W854.SingleRank18","namespace OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1",
    "/-- The remaining forward bound, for slope 19. -/\ndef H1 : Prop :=\n  30841311 ≤ ((fun a : ℕ => max a (min 1748116320732\n    (Nat.primeCounting' (19 * (a + 1322164) - 20868473) + 1)))^[850]) 1",
    "theorem main : H1 → OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2.H2 :=\n  fun slope19 => ⟨W854.SingleRank18.slope18, slope19⟩",
    "end OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1");
  return {source:body.join("\n\n")+"\n",stats:{blocks,oddSlots,last,cut,primeCount:primes.length,rankQueries:rows.length,distinctCumulativeRows:tick}};
}

import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const read = rel => readFileSync(new URL(rel, import.meta.url));
  const scope = JSON.parse(read('./scope.json'));
  const gitSha = data => createHash('sha1').update('blob '+data.length+'\0').update(data).digest('hex');
  const green = read('../slope-pairs/proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H1.lean');
  const rows = read('../18-19.json');
  if (gitSha(green)!==scope.accepted_basis || gitSha(rows)!==scope.trajectory_blob) throw Error('pinned input changed');
  const {source,stats} = buildSingleSlope(green.toString('utf8'),JSON.parse(rows));
  const data=Buffer.from(source);
  const expected=read('./'+scope.target.split('/').at(-1));
  if (!data.equals(expected) || createHash('sha256').update(data).digest('hex')!==scope.source_sha256) throw Error('slope-18 replay mismatch');
  console.log(JSON.stringify(stats));
}
