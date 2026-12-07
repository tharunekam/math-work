import assert from "node:assert/strict";
import { primary, least, pow, outside, conditional } from "./stripe_720_whole_plane.mjs";
import { gcd, file, fresh as baseExterior } from "./stripe_720_full_fresh2520.mjs";
import { coupledRows } from "./stripe_720_coupled_pencils.mjs";
import { rows, fresh as extraOrdinary, residualWeights } from "./stripe_720_ordinary_change_budget.mjs";

const cert=file("stripe-720-mixed-exterior-obstruction.json");
const T=2520,Q=2**32,S=1n<<64n;
const upper=(n,d)=>(n+d-1n)/d;
const oldOrdinary=new Set(rows.map(r=>r[0]));
const oldExterior=new Set(outside.concat(conditional,baseExterior,coupledRows).map(r=>r[1]));
assert.equal(oldOrdinary.size,cert.ordinary);
assert.equal(oldExterior.size,cert.old_exterior);
assert.equal(extraOrdinary.length,cert.fresh_ordinary);
const {weight,denominator,total}=residualWeights(T,rows);
const freshCost=extraOrdinary.reduce((n,[p,e])=>n+upper(S,BigInt(e)),0n);

function jointOrder(p){
  let e=p-1;
  for(let t=e;t>1;){
    const q=least[t];while(t%q===0)t/=q;
    while(e%q===0 && pow(2,e/q,p)===1 && pow(3,e/q,p)===1)e/=q;
  }
  return e;
}
const groups=new Map(),counts=[0,0,0,0];
let inSmall=0,oldFound=0;
for(let p=5;p<=cert.max_prime;p+=2)if(least[p]===p && !oldOrdinary.has(p)){
  const e=jointOrder(p);let rough=e;
  for(const r of primary)while(rough%r===0)rough/=r;
  if(rough===1)continue;
  const low=e/rough,high=[];
  while(rough>1){
    const q=least[rough];high.push(q);while(rough%q===0)rough/=q;
  }
  assert(high.length<=3);
  const q=high[high.length-1],held=oldExterior.has(p);
  if(held){assert.equal(high.length,1);oldFound++;}
  if(held || p<=cert.reference_small_cut)inSmall++;
  counts[high.length]++;
  if(!groups.has(q))groups.set(q,[]);
  groups.get(q).push([p,e,low,held,high.length===1]);
}
assert.deepEqual(counts.slice(1),[cert.exterior_single,cert.exterior_double,cert.exterior_triple]);
assert.equal(counts.reduce((a,b)=>a+b,0),cert.exterior_seen);
assert.equal(oldFound,cert.old_exterior);
assert.equal(inSmall,cert.exterior_at_small_cut);

function projection(p,e,h) {
  if(h===1)return [0,0];
  const x=pow(2,e/h,p),y=pow(3,e/h,p);
  const primeDivisors=primary.filter(q=>h%q===0);
  let g=y;
  for(let i=0;primeDivisors.some(q=>pow(g,h/q,p)===1);i++){
    assert(i<h);g=g*x%p;
  }
  let a=-1,b=-1,n=1;
  for(let i=0;i<h;i++){
    if(n===x)a=i;if(n===y)b=i;n=n*g%p;
  }
  assert.equal(n,1);assert(a>=0 && b>=0);
  assert.equal(gcd(h,gcd(a,b)),1);
  return [a,b];
}
const regional=new Map(),fibers=new Map(),unitGroups=new Map(),canonicalIds=new Map();
function regionalTable(h) {
  if(regional.has(h))return regional.get(h);
  const support=new Uint32Array(h*h),mass=new Float64Array(h*h);
  for(let k=0;k<T;k++){
    const off=k%h*h;
    for(let l=0;l<T;l++){
      const v=weight[k*T+l];if(v){const i=off+l%h;support[i]++;mass[i]+=v;}
    }
  }
  const table=[support,mass];regional.set(h,table);return table;
}
function histograms(h,a,b){
  const signature=[h,a,b].join(",");
  let id=canonicalIds.get(signature);
  if(!id){
    if(!unitGroups.has(h)){
      const u=[];for(let j=1;j<=h;j++)if(gcd(j,h)===1)u.push(j);
      unitGroups.set(h,u);
    }
    let best=Infinity;
    for(const u of unitGroups.get(h)){
      const x=a*u%h,y=b*u%h,key=x*(T+1)+y;
      if(key<best){best=key;id=[h,x,y].join(",");}
    }
    canonicalIds.set(signature,id);
  }
  if(fibers.has(id))return fibers.get(id);
  const [,x,y]=id.split(",").map(Number),[counts,mass]=regionalTable(h);
  const n=new Uint32Array(h),w=new Float64Array(h);
  for(let k=0;k<h;k++){
    let c=x*k%h;
    for(let l=0;l<h;l++){n[c]+=counts[k*h+l];w[c]+=mass[k*h+l];c+=y;if(c>=h)c-=h;}
  }
  const bins=[n,w];fibers.set(id,bins);return bins;
}
function activation(p,e,low){
  const h=gcd(low,T);
  if(h>420)return upper(S,BigInt(low));
  const [a,b]=projection(p,e,h),[n,w]=histograms(h,a,b);
  const cap=Math.floor((Q+low/h-1)/(low/h));
  let best=0;
  for(let i=0;i<h;i++){
    assert(Number.isSafeInteger(w[i]));
    best=Math.max(best,Math.min(w[i],n[i]*cap));
  }
  assert(Number.isSafeInteger(best));return upper(S*BigInt(best),denominator);
}
const costs=new Map();
for(const [q,entries] of groups){
  if(entries.length<q)continue;
  costs.set(q,entries.map(([p,e,low,old,single])=>[activation(p,e,low),p,old,single]));
}
for(const expected of cert.reports){
  const byQ=[];let totalHigh=0n;
  for(const [q,entries] of costs){
    const values=entries.filter(([mass,p,old,single])=>old || (expected.lim<0?single:p<=expected.lim))
      .map(e=>e[0]).sort((a,b)=>a>b?-1:a<b?1:0);
    if(values.length<q)continue;
    let tail=values.reduce((a,b)=>a+b,0n),best=upper(tail,BigInt(q)),ignore=0;
    for(let i=1;i<q;i++){
      tail-=values[i-1];const v=upper(tail,BigInt(q-i));
      if(v<best){best=v;ignore=i;}
    }
    totalHigh+=best;byQ.push([q,values.length,ignore,String(best)]);
  }
  byQ.sort((a,b)=>a[0]-b[0]);
  const n=total*S-(totalHigh+freshCost)*denominator,d=denominator*S,g=gcd(n,d);
  assert(n>0n);
  assert.deepEqual({lim:expected.lim,T,directions:fibers.size,raw:String(total),high:String(totalHigh),
    fresh:String(freshCost),margin:[String(n/g),String(d/g)],byQ},expected);
  console.log("Proved positive low share",expected.margin.join("/"),"escapes every permitted prime",
    expected.lim<0?"with a single exterior coordinate through 5M":"in the old pool or through "+expected.lim);
}
