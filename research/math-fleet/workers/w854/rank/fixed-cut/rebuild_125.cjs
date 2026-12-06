"use strict";
const fs=require("node:fs"),path=require("node:path");
const compute=function(anchors){
 const y=838, asks=anchors.map(a=>({x:a[0],rank:a[1],tag:a[2]})),end=Math.max(...asks.map(a=>a.x)),cap=524286,size=4*cap,top=Math.floor((end+1)/2);
 const maxPrime=24576,smallLimit=Math.floor(end/(y+1)),flags=new Uint8Array(smallLimit+1).fill(1);flags[0]=flags[1]=0;
 for(let p=2;p*p<flags.length;p++)if(flags[p])for(let n=p*p;n<flags.length;n+=p)flags[n]=0;
 const rank=new Uint32Array(flags.length), primes=[];for(let n=1;n<flags.length;n++){rank[n]=rank[n-1]+flags[n];if(flags[n]&&n<maxPrime)primes.push(n)}
 const pri=primes.filter(p=>p<=y), bits=new Uint32Array(Math.ceil(top/32)).fill(0xffffffff);for(const p of pri)if(p!==2)for(let n=(p-1)/2;n<top;n+=p)bits[n>>>5]&=~(1<<(n&31));
 const pop=v=>{v-=v>>>1&0x55555555;v=(v&0x33333333)+(v>>>2&0x33333333);return (((v+(v>>>4))&0x0f0f0f0f)*0x01010101)>>>24};
 let index=0,count=0;function at(stop){const whole=stop>>>5,rem=stop&31;while(index<whole)count+=pop(bits[index++]);return count+pop((bits[whole]??0)&((1<<rem)-1))}
 const stops=[...new Set(asks.map(a=>Math.floor((a.x+1)/2)))],blocks=[];let c=0;
 for(let a=0;a<top;a+=size){let hi=Math.min(a+size,top),relative=stops.filter(t=>a<t&&t<=hi);for(let j=1;j<=4&&a+j*cap<hi;j++)relative.push(a+j*cap);relative.push(hi);relative=[...new Set(relative)].sort((x,y)=>x-y);
   const list=relative.map(t=>[t-a,at(t)]);blocks.push({a,s:hi-a,c,rows:list});c=list.at(-1)[1]}
 let total=0;const unique=new Set();for(const r of asks){const stop=Math.floor((r.x+1)/2),k=Math.floor((stop-1)/size),b=blocks[k];let rr=b.rows.find(t=>b.a+t[0]===stop);const z=Math.floor(Math.sqrt(r.x)),sums=Array.from({length:Math.floor(z/1024)+1},()=>0);let n=0;
  for(let j=0;j<primes.length;j++){let p=primes[j];if(p>z)break;if(p<=y)continue;let q=Math.floor(r.x/p);unique.add(q);sums[p>>>10]+=rank[q]-j;n++}
  let pairs=sums.reduce((a,b)=>a+b,0);if(rr[1]+pri.length-1-pairs!==r.rank)throw Error("Exact rank mismatch at "+r.x);Object.assign(r,{odd_stop:stop,block:k,at:rr[0],rough:rr[1],z,sums,pairs,terms:n});total+=n}
 return {cutoff:y,primes:pri,tail_prime_rows:primes.map((p,i)=>[p,i]).filter(t=>t[0]>=23552),odd_positions:top,mask_count:blocks.length,odd_prime_passes:blocks.length*(pri.length-1),stops:blocks.reduce((s,b)=>s+b.rows.length,0),semiprime_terms:total,distinct_quotients:unique.size,asks,blocks}
};
const render=function(d){
const options="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 6000000 in\n",pair=t=>"("+t[0]+","+t[1]+")",list=arr=>"["+arr.map(pair).join(",")+"]";
let rough=`import WideRanks

/-! Shared survivor counts for the 125 upper-rank trajectory anchors.
The 141 physical sieves use the segment evaluation of @tushargupta-hy.
Each gap between consecutive certified offsets is at most 524286. -/

namespace W854.FixedRough
open H2Masks H2SegT ForwardRanks854.Wide

private def smallPrimes : List ℕ := [${d.primes.join(",")}]

private theorem valid : PrimeList (839-1) smallPrimes := by
  have enumerate : (List.range 839).filter (fun p => decide p.Prime) = smallPrimes := by decide +kernel
  rw [← enumerate]
  constructor
  · exact List.nodup_range.filter _
  · intro p
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨lt, hp⟩
      exact ⟨hp, by omega⟩
    · rintro ⟨hp, le⟩
      exact ⟨by omega, hp⟩

private abbrev Good (a : ℕ) (rs : List (ℕ × ℕ)) : Prop :=
  ∀ q ∈ rs, Fc 839 (a+q.1) = q.2

private theorem checkBlock (a s c : ℕ) (rs : List (ℕ × ℕ))
    (start : Fc 839 a = c)
    (checked : verify (segTab a s smallPrimes) s 0 c rs = true) : Good a rs :=
  verify_correct (A := a) (S := s) (k := 839) (Y := 839) (o := 0) (c := c) valid (by decide : 3 ≤ 839) (Or.inl rfl) rs start checked

private theorem zero : Fc 839 0 = 0 := by simp [Fc]

`;
for(let i=0;i<d.blocks.length;i++){const b=d.blocks[i],previous=i===0?"zero":"(h"+(i-1)+" "+pair(d.blocks[i-1].rows.at(-1))+" (by decide))";rough+=`private def r${i} : List (ℕ × ℕ) := ${list(b.rows)}
${options}private theorem h${i} : Good ${b.a} r${i} :=
  checkBlock ${b.a} ${b.s} ${b.c} r${i} ${previous} (by decide +kernel)

`}
for(const a of d.asks)rough+=`theorem rough${a.x} : Fc 839 ((${a.x}+1)/2) = ${a.rough} :=
  h${a.block} (${a.at},${a.rough}) (by decide)

`;
rough+="end W854.FixedRough\n\n#print axioms W854.FixedRough.rough590237761\n";
let exact=`import FixedRoughAnchors
import SharedRanks
import IndexedTable

/-! Absolute prime ranks for every anchor in the W854 8191-cut lower trajectory.
The 838-cut physical sieve uses 144 odd primes. The semiprime correction uses
the certified wheel rank through 710000 and the reusable indexed prime lists
of W854. The Meissel count and the source contributors are cited in SharedRanks. -/

namespace W854.FixedAnchors
open H2SegT CompactRank10425Wheel W854.IndexedPairs W854.IndexedTable

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime

private def b23 : List (ℕ × ℕ) := ${list(d.tail_prime_rows)}

${options}private theorem e23 : encode table test (List.range' 23552 1024) = b23 := by decide +kernel
private def prefix24 := prefix23 ++ b23
private theorem eprefix24 : encode table test (List.range' 0 24576) = prefix24 :=
  encode_interval_join table test 0 23552 1024 _ _ eprefix23 e23

private theorem cutRank : table 838 = 145 := by decide +kernel

private theorem derive (x z rough pairs rank n : ℕ) {ps : List (ℕ × ℕ)}
    (encoded : encode table test (List.range' 0 n) = ps)
    (bounds : 838 ≤ x ∧ x < 839^3 ∧ x < (z+1)^2 ∧ z*z ≤ x ∧ z ≤ 710000 ∧ x/839 ≤ 710000 ∧ z+1 ≤ n)
    (sieved : Fc 839 ((x+1)/2) = rough)
    (counted : currentSum table x 838 z ps = pairs)
    (balance : 1+rank+pairs = rough+145) : Nat.primeCounting x = rank := by
  obtain ⟨start, cube, upper, lower, small, quotient, length⟩ := bounds
  apply W854.FixedCut.from_fixed_cut table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide : 2 ≤ 838) start cube upper lower (by decide) small quotient sieved
    (to_semiprime table test x 838 z n pairs length encoded counted)
  simpa only [cutRank] using balance

`;
for(const a of d.asks){const m=a.sums.length;exact+=`${options}theorem rank${a.x} : Nat.primeCounting ${a.x} = ${a.rank} :=
  derive ${a.x} ${a.z} ${a.rough} ${a.pairs} ${a.rank} ${m*1024}
    eprefix${m} (by decide) W854.FixedRough.rough${a.x} (by decide +kernel) (by decide)

`;}
exact+=`def anchors : List (ℕ × ℕ) := ${list(d.asks.map(a=>[a.x,a.rank]))}
private def Checked (rs : List (ℕ × ℕ)) : Prop := ∀ row ∈ rs, Nat.primeCounting row.1 = row.2
private theorem prepend (x r : ℕ) {tail : List (ℕ × ℕ)} (h : Nat.primeCounting x = r)
    (t : Checked tail) : Checked ((x,r)::tail) := by
  intro row hr
  obtain rfl | inside := List.mem_cons.mp hr
  · exact h
  · exact t row inside

private theorem empty : Checked [] := by simp [Checked]
${options}theorem allAnchors : ∀ row ∈ anchors, Nat.primeCounting row.1 = row.2 :=
  ${d.asks.reduceRight((tail,a)=>`prepend ${a.x} ${a.rank} rank${a.x} (${tail})`,"empty")}

end W854.FixedAnchors

#print axioms W854.FixedAnchors.allAnchors
`;
return {rough,exact}
};
const certificate=JSON.parse(fs.readFileSync(path.resolve(__dirname,"../lower-trajectories/8191-trajectory.json"),"utf8"));
const data=compute(certificate.example.anchors),sources=render(data);
for(const [name,text] of [["125-anchors.json",JSON.stringify(data,null,1)+"\n"],["FixedRoughAnchors.lean",sources.rough],["FixedAbsoluteAnchors.lean",sources.exact]]) {
  if (text!==fs.readFileSync(path.resolve(__dirname,name),"utf8")) throw new Error("Regeneration mismatch for "+name);
}
console.log(JSON.stringify({anchors:data.asks.length,physical_masks:data.mask_count,semiprime_terms:data.semiprime_terms}));
