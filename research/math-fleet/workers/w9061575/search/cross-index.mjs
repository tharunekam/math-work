// Enumerate every admissible witness triple for the indispensable upper half of 1..86.
import {primeIndex} from "./prime-index.mjs";
import {readFileSync} from "node:fs";

const limit = 300000000;
const verifiedCutoff = 16087;
const {at,rank,prime} = primeIndex(limit);
function gcd(a,b) {
  while (b) [a,b]=[b,a%b];
  return a;
}
const seeds = new Map();
for (let n=44;n<=86;n++) {
  for (let i=1;;i++) {
    const p=at(n*i);
    if(p*p-2>=limit) break;
    for (let j=i+1;;j++) {
      const q=at(n*j), s=p*q-2;
      if(s>limit) break;
      if(!prime(s)) continue;
      const rk=rank(s);
      if(rk%n!==0) continue;
      const key=p+","+q;
      if(!seeds.has(key)) seeds.set(key,{p,q,s,g:gcd(rk,n*gcd(i,j))});
    }
  }
}
const file=new URL("../verification/fixed-child-counts.json",import.meta.url);
const recorded=new Map(JSON.parse(readFileSync(file,"utf8")).map(v=>[v.x,v.cells.reduce((a,c)=>a+c[2],0)]));
const cutoffs = index=>at(index+5);
const costs = new Map();
function transitionCost(x) {
  if(x<200000) return 0;
  if(costs.has(x)) return costs.get(x);
  function direct(n,i) {
    const p=cutoffs(i);
    return i===0 || n<=p || (n<200000 && n<=p*p);
  }
  // Four additional levels are closed by the fixed formula, independently of their numeric results.
  const terminal=(n,i)=>i<=4 || direct(n,i);
  function trace(n,i) {
    if(terminal(n,i)) return 1;
    const j=i-1, y=Math.floor(n/cutoffs(i));
    return 1+trace(n,j)+(terminal(y,j)?0:trace(y,j));
  }
  let a=0,total=0;
  while(cutoffs(a+1)**2<=x) a++;
  for(let j=0;j<a;j++) {
    const y=Math.floor(x/cutoffs(j+1));
    if(!terminal(y,j)) total+=trace(y,j);
  }
  if(recorded.has(x) && recorded.get(x)!==total) throw Error("reference trace mismatch: "+x);
  costs.set(x,total);
  return total;
}
const candidates=[...seeds.values()].filter(r=>r.s<verifiedCutoff**2);
for(const t of candidates) {
  t.upper=Array.from({length:43},(_,i)=>i+44).filter(n=>t.g%n===0);
  t.steps=[t.p,t.q,t.s].reduce((s,p)=>s+transitionCost(p),0);
}
const byPrime=new Map();
for(const t of candidates) {
  for(const p of [t.p,t.q,t.s]) {
    if (p<200000) continue;
    if(!byPrime.has(p)) byPrime.set(p,new Set());
    byPrime.get(p).add(t);
  }
}
// Otherwise distinct high-prime overlap can couple independent single-row choices.
for(const [p,v] of byPrime) {
  if(v.size>1 && new Set([...v].flatMap(x=>x.upper)).size>1)
    throw Error("cross-group shared ranks require a joint optimizer: "+p);
}
const multi=candidates.filter(t=>t.upper.length>1);
const choices=[];
for(let mask=0;mask<(1<<multi.length);mask++) {
  const chosen=multi.filter((_,i)=>(mask>>i)&1);
  let possible=true;
  for(let n=44;n<=86;n++) {
    if(chosen.some(t=>t.upper.includes(n))) continue;
    const eligible=candidates.filter(t=>t.upper.length===1&&t.upper[0]===n)
      .sort((a,b)=>a.steps-b.steps || a.s-b.s);
    if(!eligible.length){possible=false;break;}
    chosen.push(eligible[0]);
  }
  if(!possible) continue;
  const ranks=new Set(chosen.flatMap(r=>[r.p,r.q,r.s]));
  const high=[...ranks].filter(x=>x>=200000);
  const steps=high.reduce((z,x)=>z+transitionCost(x),0);
  if(!Array.from({length:86},(_,i)=>i+1).every(n=>chosen.some(t=>t.g%n===0)))
    throw Error("an index was lost");
  choices.push({seed_count:chosen.length,prime_ranks:ranks.size,high_ranks:high.length,steps});
}
choices.sort((a,b)=>a.steps-b.steps);
console.log(JSON.stringify({search_limit:limit,cutoff:verifiedCutoff,triples:seeds.size,
  within_cutoff:candidates.length,multiple_upper_groups:multi.map(t=>({s:t.s,covered:t.upper})),
  feasible_cost_minima:choices},null,2));
