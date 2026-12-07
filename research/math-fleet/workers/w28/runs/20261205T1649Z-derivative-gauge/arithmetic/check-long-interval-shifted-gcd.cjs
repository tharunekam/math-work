"use strict";
const assert = require("node:assert/strict");
function gcd(a,b) {while (b) {const r=a%b; a=b; b=r;} return a;}
function product(a) {return a.reduce((v,x)=>v*x,1);}
function bits(s) {let n=0; while(s) {s&=s-1; n++;} return n;}
function subsets(mask) {
  const result=[];
  for(let s=mask;;s=(s-1)&mask){result.push(s); if(!s)return result;}
}
function choose(n,k) {
  if(k>n)return 0;
  let v=1; for(let i=0;i<k;i++)v=v*(n-i)/(i+1);
  return Math.round(v);
}
function run() {
 const primes=[2,3,5,7,11,13,17], stats={supports:0,reduced_residues:0,individual_divisor_masses:0,signed_test_profiles:0,truncated_pointwise_bounds:0,exact_prime_rows:0,actual_shifted_primes:0,coprime_shifted_primes:0,nontrivial_shifted_primes:0,actual_horizon_tests:0};
 for(let mask=0;mask<1<<primes.length;mask++){
  const factors=primes.filter((_,i)=>mask&(1<<i)), A=product(factors), phi=product(factors.map(l=>l-1));
  const all=(1<<factors.length)-1, subs=subsets(all), counts=new Map(), expected=[];
  for(let r=1;r<=A;r++){
   if(gcd(r,A)!==1)continue;
   const d=gcd(r-1,A);
   counts.set(d,1+(counts.get(d)||0));
   stats.reduced_residues++;
  }
  assert.equal([...counts.values()].reduce((a,x)=>a+x,0),phi);
  for(const s of subs){
   const d=product(factors.filter((_,i)=>s&(1<<i)));
   const rate=product(factors.filter((_,i)=>!(s&(1<<i))).map(l=>l-2));
   assert.equal(counts.get(d)||0,rate);
   expected[s]=rate; stats.individual_divisor_masses++;
  }
  for(let salt=0;salt<4;salt++){
   const test=Array.from({length:all+1},(_,s)=>((s*s+13*salt*s+11*s+salt)%7)-3);
   const mob=test.map((_,s)=>subsets(s).reduce((v,b)=>v+((bits(s)-bits(b))%2?-1:1)*test[b],0));
   for(const s of subs){
    const ids=subsets(s);
    assert.equal(ids.reduce((a,i)=>a+mob[i],0),test[s]);
    for(let j=0;j<=factors.length;j++){
     const cut=ids.filter(i=>bits(i)<=j).reduce((a,i)=>a+mob[i],0);
     assert(Math.abs(test[s]-cut)<=3*(1+3**(j+1))*choose(bits(s),j+1));
     stats.truncated_pointwise_bounds++;
    }
   }
   const direct=subs.reduce((a,s)=>a+expected[s]*test[s],0);
   const expanded=subs.reduce((a,s)=>a+mob[s]*phi/product(factors.filter((_,i)=>s&(1<<i)).map(p=>p-1)),0);
   assert.equal(direct,expanded);
   stats.signed_test_profiles++;
  }
  stats.supports++;
 }
 const isPrime=Array(70000).fill(true);
 isPrime[0]=isPrime[1]=false;
 for(let p=2;p*p<isPrime.length;p++)if(isPrime[p])for(let i=p*p;i<isPrime.length;i+=p)isPrime[i]=false;
 for(const factors of [[2,3],[3,5],[5,7,11],[3,11,17],[7,13,17],[3,5,7,11]])for(const T of [729,4096,16384,32768]){
  const A=product(factors),phi=product(factors.map(l=>l-1)),low=Math.floor(phi*T/A),high=Math.floor(phi*T/A+T);
  let direct=0,inclusion=0;
  const divisors=subsets((1<<factors.length)-1).map(s=>[product(factors.filter((_,i)=>s&(1<<i))),bits(s)%2?-1:1]);
  for(let p=low+1;p<=high;p++){
   if(!isPrime[p]||p<=Math.max(...factors))continue;
   const hit=gcd(A,p-1)===1,den=A*p-phi*T;
   if(hit){stats.coprime_shifted_primes++;direct++;}else stats.nontrivial_shifted_primes++;
   inclusion+=divisors.reduce((z,[m,sign])=>z+((p-1)%m===0?sign:0),0);
   for(const X of [2*T,4*T,10*T,120*T]){
    const actual=BigInt(A)*BigInt(T)*BigInt(p)<=BigInt(X)*BigInt(den);
    const clipped=BigInt(den)*BigInt(X-T)>=BigInt(T)**2n*BigInt(phi);
    assert.equal(actual,clipped); stats.actual_horizon_tests++;
   }
   stats.actual_shifted_primes++;
  }
  assert.equal(direct,inclusion); stats.exact_prime_rows++;
 }
 return stats;
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
