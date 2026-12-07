import assert from "node:assert/strict";
import { fresh } from "./stripe_720_ordinary_change_budget.mjs";
import { file } from "./stripe_720_full_fresh2520.mjs";
import { pow, primary } from "./stripe_720_whole_plane.mjs";
const cert=file("fresh-ordinary-minimum-cell.json");
assert.equal(fresh.length,cert.fresh_count);
assert(fresh.some(([p,e])=>p===cert.supplier&&e===cert.step));
assert.equal(Math.min(...fresh.map(r=>r[1])),cert.step);
const candidates=freshMass(fresh,cert.step-1);
assert.deepEqual(candidates,cert.raw_candidates);
const rows=fresh.map(([p,e])=>[p,e,primary.filter(q=>e%q===0).map(q=>{
  const x=pow(2,e/q,p),y=pow(3,e/q,p);
  if(x===1){assert.notEqual(y,1);return[q,-1];}
  let t=1;for(let d=0;d<q;d++){if(t===y)return[q,d];t=t*x%p;}
  throw Error("direction not found");
})]);
const bounds=candidates.map(([H])=>preciseCut(H,rows));
assert.deepEqual(bounds,cert.conditional_bounds);
assert(bounds.every(b=>BigInt(b.units)<(1n<<64n)));
console.log("The least full translated square step for these",fresh.length,"fresh ordinary suppliers is",cert.step,"realized by",cert.supplier);
function freshMass(rows,limit){
  const divisors=Array.from({length:limit+1},()=>0n),phi=Uint32Array.from({length:limit+1},(_,i)=>i);
  for(let p=2;p<=limit;p++)if(phi[p]===p)for(let j=p;j<=limit;j+=p)phi[j]-=phi[j]/p;
  const S=1n<<48n;
  for(const [p,e]of rows){const w=(S+BigInt(e)-1n)/BigInt(e);
    for(let d=1;d*d<=e;d++)if(e%d===0){if(d<=limit)divisors[d]+=w;if(e/d!==d&&e/d<=limit)divisors[e/d]+=w;}
  }
  const masses=Array(limit+1).fill(0n);
  for(let d=1;d<=limit;d++)if(divisors[d])for(let h=d;h<=limit;h+=d)masses[h]+=BigInt(phi[d])*divisors[d];
  return Array.from({length:limit},(_,i)=>[i+1,String(masses[i+1])]).filter(r=>BigInt(r[1])>=S);
}
function preciseCut(H,all){
 const gcd=(a,b)=>b?gcd(b,a%b):a, S=1n<<64n;
 const rows=all.map(([p,e,dirs])=>{
   const n=e/gcd(e,H);return{p,n,ds:dirs.filter(([q])=>n%q===0)};
 }).sort((a,b)=>a.n-b.n||a.p-b.p);
 // One or two primitive forms can be imposed independently at each residue prime.
 function extend(state,row){
   for(const [q,d] of row.ds){const ds=state.get(q);if(ds && (ds.length===2 || ds.includes(d)))return false;}
   for(const [q,d] of row.ds){if(!state.has(q))state.set(q,[]);state.get(q).push(d);}
   return true;
 }
 const state=new Map(),base=rows.filter(r=>extend(state,r)),used=new Set(base.map(r=>r.p));
 function complement(chosen){
   let a=1n,b=1n;for(const r of chosen){a*=BigInt(r.n-1);b*=BigInt(r.n);}return [a,b];
 }
 const ceil=(a,b)=>(a+b-1n)/b;
 const [a,b]=complement(base);let bound=ceil(S*(b-a),b);
 for(const row of rows)if(!used.has(row.p)){
   const compatible=new Map();extend(compatible,row);
   const [x,y]=complement(base.filter(r=>extend(compatible,r)));
   bound+=ceil(S*x,y*BigInt(row.n));
 }
 return{H,units:String(bound),base:base.map(r=>r.p)};
}
