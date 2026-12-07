import assert from "node:assert/strict";
import { pow } from "./stripe_720_whole_plane.mjs";
import { file, gcd, rosterDigest } from "./stripe_720_full_fresh2520.mjs";
import { rows, fresh, residualWeights } from "./stripe_720_ordinary_change_budget.mjs";

const certificate=file("stripe-720-ordinary-direction-core.json");
const T=certificate.T;
const scale=2n**64n;
const ceil=(n,d)=>(n+d-1n)/d;

function freshDirection(p,e) {
  const h=gcd(T,e);
  if(h===1)return [p,e,0,0];
  const x=pow(2,e/h,p),y=pow(3,e/h,p),divisors=[];
  for(let q=2,n=h;q<=n;q++)if(n%q===0){
    divisors.push(q);while(n%q===0)n/=q;
  }
  let g=y;
  for(let t=0;divisors.some(q=>pow(g,h/q,p)===1);t++){
    assert(t<h);g=g*x%p;
  }
  let value=1,a=-1,b=-1;
  for(let t=0;t<h;t++){
    if(value===x)a=t;
    if(value===y)b=t;
    value=value*g%p;
  }
  assert.equal(value,1);assert(a>=0 && b>=0);
  assert.equal(gcd(h,gcd(a,b)),1);
  return [p,e,a,b];
}

const frozen=rows.filter(r=>r[1]<=certificate.order_cutoff);
const tail=rows.filter(r=>r[1]>certificate.order_cutoff).concat(fresh.map(([p,e])=>freshDirection(p,e)));
const fixedPhases=frozen.map(([p,e,a,b,c])=>{
  const h=gcd(e,T);return [p,e,h,a%h,b%h,c%h];
}).filter(r=>r[2]>1).sort((a,b)=>a[0]-b[0]);
assert.deepEqual(fixedPhases,certificate.fixed_phases);
assert.equal(rosterDigest(fixedPhases),certificate.fixed_phases_sha256);
assert.equal(frozen.length,certificate.fixed);
assert.equal(tail.length,certificate.other);
const {weight,denominator,total}=residualWeights(T,frozen);
assert.equal(String(total),certificate.total);

const occupancy=new Map(),units=new Map(),normalized=new Map(),maxSupport=new Map();
function supportByResidues(h){
  if(occupancy.has(h))return occupancy.get(h);
  const table=new Uint32Array(h*h);
  for(let k=0;k<T;k++){
    const start=(k%h)*h;
    for(let l=0;l<T;l++)if(weight[k*T+l]>0)table[start+(l%h)]++;
  }
  occupancy.set(h,table);
  return table;
}
function canonical(h,a,b){
  const id=[h,a,b].join(",");
  if(normalized.has(id))return normalized.get(id);
  if(!units.has(h)){
    const group=[];for(let j=1;j<=h;j++)if(gcd(j,h)===1)group.push(j);
    units.set(h,group);
  }
  let choice=Infinity,x=0,y=0;
  for(const j of units.get(h)){
    const u=j*a%h,v=j*b%h,rank=u*(T+1)+v;
    if(rank<choice){choice=rank;x=u;y=v;}
  }
  const result=[h,x,y].join(",");normalized.set(id,result);
  return result;
}
function largestSupport(h,a,b){
  const id=canonical(h,a%h,b%h);
  if(maxSupport.has(id))return maxSupport.get(id);
  const [,x,y]=id.split(",").map(Number),hist=new Uint32Array(h),table=supportByResidues(h);
  for(let k=0;k<h;k++){
    let phase=x*k%h;
    for(let l=0;l<h;l++){
      hist[phase]+=table[k*h+l];phase+=y;if(phase>=h)phase-=h;
    }
  }
  const top=Math.max(...hist);
  maxSupport.set(id,top);
  return top;
}
let freeCost=0n;
for(const [p,e,a,b] of tail){
  const h=gcd(T,e);
  if(h>certificate.projection_limit){freeCost+=ceil(scale,BigInt(e));continue;}
  const top=largestSupport(h,a,b);
  freeCost+=ceil(scale*BigInt(top)*BigInt(h),BigInt(T*T)*BigInt(e));
}
assert.equal(maxSupport.size,certificate.dirs);
assert.equal(String(freeCost),certificate.dyn);
const num=total*scale-freeCost*denominator,den=denominator*scale,g=gcd(num,den);
assert.deepEqual([String(num/g),String(den/g)],certificate.margin);
assert(num>0n);
console.log("Preserving only",fixedPhases.length,"coarse phases forces surviving share at least",
  certificate.margin.join("/"),"despite allowing every other ordinary phase to vary.");
