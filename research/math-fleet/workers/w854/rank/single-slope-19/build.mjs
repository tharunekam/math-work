/** Complete the remaining slope using the checked interface exported by the
 * slope-18 reduction. Only the last 352 million integer positions need a new
 * continuous sieve. The 20 earlier queries each reuse one certified boundary. */
export function buildLastSlope(parent, data) {
  const priorCut=15430, priorPrimes=1802, width=262144, start=119013376;
  const inputs=data.rows["19"];
  const low=inputs.filter(r=>Math.floor(r.argument/2)<=start);
  const high=inputs.filter(r=>Math.floor(r.argument/2)>start);
  const blocks=Math.ceil((Math.floor(high.at(-1).argument/2)-start)/width);
  const slots=start+blocks*width, last=2*slots-1, cut=Math.floor(Math.sqrt(last))+2;
  const composite=new Uint32Array(Math.ceil(slots/32));composite[0]=1;
  for(let p=3;p*p<=last;p+=2){
    const i=(p-1)>>1;
    if(composite[i>>>5]&(1<<(i&31)))continue;
    for(let j=(p*p-1)/2;j<slots;j+=p)composite[j>>>5]|=1<<(j&31);
  }
  const primes=[2];
  for(let p=3;p<cut;p+=2){const i=(p-1)>>1;if(!(composite[i>>>5]&(1<<(i&31))))primes.push(p);}
  const pi=new Map(), wanted=new Set([start]);
  for(const r of inputs)wanted.add(Math.floor(r.argument/2));
  for(let i=1;i<=blocks;i++)wanted.add(start+i*width);
  let pos=0,pis=1;
  for(const end of [...wanted].sort((a,b)=>a-b)){
    while(pos<end&&(pos&31)){if(!(composite[pos>>>5]&(1<<(pos&31))))pis++;pos++;}
    while(pos+32<=end){
      let x=composite[pos>>>5];x-=(x>>>1)&0x55555555;
      x=(x&0x33333333)+((x>>>2)&0x33333333);
      pis+=32-((((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24);pos+=32;
    }
    while(pos<end){if(!(composite[pos>>>5]&(1<<(pos&31))))pis++;pos++;}
    pi.set(end,pis);
  }
  for(const r of inputs)if(pi.get(Math.floor(r.argument/2))!==r.rank)throw Error("rank "+r.iteration);
  const boundary=new Map([...parent.matchAll(/theorem boundary(\d+) : Fc 15430 (\d+) = (\d+)/g)]
    .map(m=>[+m[1],{start:+m[2],fc:+m[3]}]));
  const pivot=boundary.get(start/width);
  if(pivot.start!==start||pivot.fc+priorPrimes-1!==pi.get(start))throw Error("old-to-new anchor mismatch");
  const tag="namespace W854.SingleRank18", base=parent.indexOf(tag), zero=parent.indexOf("theorem boundary0 :",base);
  if(base<0||zero<base)throw Error("missing registered public rank interface");
  const shared=parent.slice(base,zero).replaceAll("W854.SingleRank18","W854.LastRank19")
    .replace(/\b15429\b/g,String(cut-1)).replace(/\b15430\b/g,String(cut))
    .replace(/\b1802\b/g,String(primes.length)).replace(/def primesTable : List ℕ := \[[^\n]+\]/,
      "def primesTable : List ℕ := ["+primes.join(",")+"]");
  const basePi=pi.get(start), baseFc=basePi-primes.length+1, arg=2*start+1;
  const opt="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n";
  const docs=["import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1",
    "/-! The last forward bound for the counterexample of Khai-Hoan Nguyen-Dang. We reuse @tharunekam's certified slope-18 survivor boundary and @tushargupta-hy's segmented sieve for @Wrosoly's reduction. -/",
    shared+"theorem boundary0 : Fc "+cut+" "+start+" = "+baseFc+" := by\n"+
    "  have old : Nat.primeCounting' "+arg+" = "+basePi+" :=\n"+
    "    strictRank (k := "+priorCut+") (arg := "+arg+") (r := "+pivot.fc+") (n := "+priorPrimes+")\n"+
    "      (by decide) (by decide) (by decide) (by decide) W854.SingleRank18.boundary"+start/width+" W854.SingleRank18.basePrimes\n"+
    "  have fresh : Nat.primeCounting' "+arg+" = Fc "+cut+" "+start+" + "+primes.length+" - 1 :=\n"+
    "    strictRank (k := "+cut+") (arg := "+arg+") (r := Fc "+cut+" "+start+") (n := "+primes.length+")\n"+
    "      (by decide) (by decide) (by decide) (by decide) rfl basePrimes\n"+
    "  omega"];
  for(const r of low){
    const end=Math.floor(r.argument/2),i=Math.floor((end-1)/width),pre=boundary.get(i);
    const d=end-pre.start, fc=r.rank-priorPrimes+1;
    docs.push(opt+"private noncomputable def early"+r.iteration+" : PLift (W854.SingleRank18.Checked "+
      pre.start+" "+pre.fc+" [("+d+","+fc+")]) := ⟨by decide +kernel⟩",
      opt+"theorem rank"+r.iteration+" : Nat.primeCounting' "+r.argument+" = "+r.rank+" :=\n"+
      "  W854.SingleRank18.point "+d+" "+fc+" W854.SingleRank18.boundary"+i+" early"+r.iteration+".down");
  }
  const buckets=Array.from({length:blocks},()=>new Map());
  for(const r of high){const e=Math.floor(r.argument/2),i=Math.floor((e-start-1)/width);
    buckets[i].set(e-start-i*width,r.rank-primes.length+1);}
  let baseCount=baseFc;
  for(let i=0;i<blocks;i++){
    const off=start+i*width,stop=pi.get(off+width)-primes.length+1,q="q"+i,c="Checked "+off+" "+baseCount+" "+q;
    buckets[i].set(width,stop);
    docs.push(opt+"def "+q+" : List (ℕ × ℕ) := ["+[...buckets[i]].map(([a,b])=>"("+a+","+b+")").join(",")+"]",
      opt+"private noncomputable def sealed"+i+" : PLift ("+c+") := ⟨by decide +kernel⟩",
      "theorem ok"+i+" : "+c+" := sealed"+i+".down",
      opt+"theorem boundary"+(i+1)+" : Fc "+cut+" "+(off+width)+" = "+stop+" := boundary boundary"+i+" ok"+i);
    baseCount=stop;
  }
  for(const r of high){const e=Math.floor(r.argument/2),i=Math.floor((e-start-1)/width),d=e-start-i*width;
    docs.push(opt+"theorem rank"+r.iteration+" : Nat.primeCounting' "+r.argument+" = "+r.rank+
      " := point "+d+" "+(r.rank-primes.length+1)+" boundary"+i+" ok"+i);}
  docs.push("open W854.Forward",opt+"def values19 : List ℕ := ["+inputs.map(r=>r.next).join(",")+"]",
    opt+"def ranks19 : List (ℕ × ℕ) := ["+inputs.map(r=>"("+r.argument+","+r.rank+")").join(",")+"]",
    opt+"theorem checked19 : AllRanks ranks19 :=\n  ⟨"+inputs.map(r=>"rank"+r.iteration+".ge").join(", ")+", trivial⟩",
    opt+"theorem slope19 : 30841311 ≤ (step 19)^[850] 1 :=\n  certifiedRanks values19 ranks19 (by decide +kernel) (by decide +kernel)\n    (by decide +kernel) (by decide +kernel) (allRanks_sound checked19)",
    "end W854.LastRank19","theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1.H1 := W854.LastRank19.slope19");
  return {source:docs.join("\n\n")+"\n",stats:{blocks,width,start,slots,cut,primes:primes.length,
    old_pivot:basePi,prior_fc:pivot.fc,new_fc:baseFc,early:low.length,late:high.length,rankQueries:inputs.length}};
}

import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const read = rel => readFileSync(new URL(rel, import.meta.url));
  const scope = JSON.parse(read('./scope.json'));
  const hash = data => createHash('sha1').update('blob '+data.length+'\0').update(data).digest('hex');
  const parent = read('../single-slope-18/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.lean');
  const input = read('../18-19.json');
  if (hash(parent)!==scope.prerequisite_blob || hash(input)!==scope.arithmetic_source_blob) throw Error('input changed');
  const {source,stats}=buildLastSlope(parent.toString('utf8'),JSON.parse(input));
  const bytes=Buffer.from(source);
  if (!bytes.equals(read('./'+scope.target.split('/').at(-1))) || createHash('sha256').update(bytes).digest('hex')!==scope.source_sha256)
    throw Error('slope-19 replay mismatch');
  console.log(JSON.stringify(stats));
}
