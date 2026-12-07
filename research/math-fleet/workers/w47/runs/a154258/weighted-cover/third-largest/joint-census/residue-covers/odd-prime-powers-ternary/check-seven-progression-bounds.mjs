import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {progressionResidues} from './ProgressionCutoff.mjs';
import {exactMixedLow,factorGroups,tailPower} from './powers-arithmetic.mjs';
import {retainedPrices,readCore,sieveRows,certifiedPrime,hints} from './check-7-unbounded.mjs';

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const first=read('seven-progression-products-22.json');
const second=read('seven-additional-products.json');
const previousMasks=read('seven-partial-residue-caps.json');
const prices=new Map([...retainedPrices].map(([m,rows])=>[m,rows.map(r=>({...r,charge:[...r.charge]}))]));
const unit=1n<<80n,ceil=(x,y)=>(x+y-1n)/y;
const gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x;};
function root(n,e){
  let lo=0n,hi=1n;
  while(hi**e<=n)hi*=2n;
  while(hi-lo>1n){const m=(lo+hi)/2n;if(m**e<=n)lo=m;else hi=m;}
  return lo;
}
function checkDirectPrime(n){
  assert(Number.isSafeInteger(n)&&n>=2);
  for(let k=2;k*k<=n;k++)assert(n%k!==0);
}
const verifiedInputs=new Map();
function recount(row,explicit,R,m,a,k,provenPrime=()=>false){
  if(!verifiedInputs.has(row.T)){
    verifiedInputs.set(row.T,{explicit:[...explicit],R,m,a,k});
  }
  assert.equal(row.T,2*row.h);
  assert.equal(row.h,a*7**m*3**k);
  if(row.cofactor!==undefined)assert.equal(row.cofactor,String(R));
  const computed=progressionResidues(row.h,row.multiplier,R);
  assert.deepEqual(computed,row.progressions);
  const small=[...explicit];
  for(const value of row.new_primes??[]){
    const p=BigInt(value);
    if(!provenPrime(p))checkDirectPrime(Number(p));
    assert.equal(R%p,0n);assert(!small.includes(String(p)));
    while(R%p===0n)R/=p;
    small.push(String(p));
  }
  for(const v of computed)assert.equal(gcd(R,BigInt(v.remainder)),1n);
  const h=BigInt(row.h),L=h*BigInt(row.multiplier),wa=k?9n:1n,wb=k?4n:1n;
  const cg=root(864n*BigInt(a*a)*h*h,3n);
  function hit(p){const linear=48n*h*h/p,upper=linear>cg?linear:cg;return upper<2n*h?upper:2n*h;}
  let quota=0n,x=1n;
  while(x*(L+1n)<=R){x*=L+1n;quota++;}
  let charge=0n;
  if(R>1n){
    assert(quota>0n);
    const atLeast=root(R,quota);
    charge=ceil(unit*wa*((quota-1n)*hit(L)+hit(atLeast>L?atLeast:L)),wb*h*h);
  }
  const both=[charge,charge],mask=previousMasks[row.T];
  for(const p of small){
    const analytic=ceil(unit*wa*hit(BigInt(p)),wb*h*h);
    const item=mask?.rows.find(v=>v[0]===p);
    for(const side of [0,1]){
      const v=item?ceil(unit*BigInt(item[side+1]),16n*BigInt(mask.d)**2n):analytic;
      both[side]+=v<analytic?v:analytic;
    }
  }
  const current=prices.get(m).find(r=>r.a===a&&r.k===k);
  for(const side of [0,1])if(both[side]<current.charge[side])current.charge[side]=both[side];
  const context=verifiedInputs.get(row.T);
  context.lastQuota=Number(quota);
  context.lastMultiplier=row.multiplier;
  return Number(quota);
}
const oldPeriods=new Map(first.map(row=>[row.T,row])),newPeriods=new Map(second.map(row=>[row.T,row]));
let checked=0;
for(let m=1;m<=5;m++){
  const records=sieveRows.filter(r=>r.m===m);
  for(const g of factorGroups(7,m,records,hints,certifiedPrime,0)){
    const row=oldPeriods.get(Number(g.T));if(!row)continue;
    assert.equal(g.unknown.length,1);
    assert.equal(recount(row,g.explicit,BigInt(g.unknown[0][0]),m,g.a,g.k),row.final_quota);
    checked++;
  }
  for(const g of exactMixedLow(7,records,readCore,155000,0,m).parts){
    const T=2*7**m*g.a*3**g.k,row=newPeriods.get(T);if(!row)continue;
    assert.equal(recount(row,g.recognized,BigInt(g.remaining),m,g.a,g.k),row.final_quota);
    checked++;
  }
}
assert.equal(checked,first.length+second.length);
const terminal=ceil(4000n*unit,3n**21n);
function bound(A,J){
 const numerators=[0,1].map(side=>{
  let cost=30774088320338620953867n+(A===null?tailPower(7n,15n):0n);
  for(let m=1;m<=(A??14);m++){
    for(const z of prices.get(m))if(J===null||z.k<=J+1)cost+=z.charge[side];
    if(J===null)cost+=terminal;
  }
  const p=readCore[1].parities[side];
  return String(BigInt(p.base)*unit-BigInt(p.total)*cost);
 });
 return {maximum7:A,maximum3:J,denominator:String(BigInt(readCore[1].parities[0].total)*unit),numerators};
}
const expected=read('seven-product-bounds.json');
const proved=expected.map(e=>bound(e.maximum7,e.maximum3));
assert.deepEqual(proved,expected);
console.log('Exact progression-product bounds',JSON.stringify(proved));

export {verifiedInputs, recount, bound};
