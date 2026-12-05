"use strict";

const {findRow: previousRow, primeRows, charges: oldCharges, seedOK, possiblyPrime, K, budget} = require("./high_horizon.cjs");
const excluded = new Set([23n, 137n, 547n]);
const asJSON=x=>x<=BigInt(Number.MAX_SAFE_INTEGER)?Number(x):x.toString();
const max=(a,b)=>a>b?a:b;
const ceilDiv=(a,b)=>(a+b-1n)/b;
const {proposePrices} = require("./linear_prices.cjs");
function charges(st,rows,z,H,scale) {
  const old=oldCharges(st,rows,z,H,scale);
  if(old)return old;
  // Floating proposals can be low by one at an exact power-of-two boundary.
  // The adjusted integer vector below satisfies the exact dyadic inequalities.
  const data=rows.filter(t=>t.q>=z).map(t=>({...t,q:Number(t.q)}));
  const proposal=proposePrices(st,Number(z),Number(H),data,Number(scale));
  if(!proposal||proposal.some(q=>!Number.isSafeInteger(q)))return null;
  const floor=ceilDiv(2n*scale,H-1n);
  const prices=proposal.map(q=>max(BigInt(q),floor));
  for(const t of rows){
    if(t.q<z||(!t.j&&!t.indices.length))continue;
    const target=ceilDiv(2n*scale,t.q-1n);
    const paid=t.indices.reduce((n,i)=>n+prices[i+1],BigInt(t.j)*prices[0]);
    if(paid<target){if(t.indices.length)prices[t.indices[0]+1]+=target-paid;
      else prices[0]+=ceilDiv(target-paid,BigInt(t.j));}
  }
  if(prices.some(q=>q>BigInt(Number.MAX_SAFE_INTEGER)))return null;
  return prices.map(Number);
}
function mersenneExponent(z) {
  return [2,3,5,7,13,17,19,31,61,89,107,127,521].find(k=>(1n<<BigInt(k))-1n>=z);
}
function successors(st,rows,z) {
  return rows.filter(t=>BigInt(st.b)<t.q&&t.q<z&&!excluded.has(t.q)).map(t=>({
    level:st.level-1,b:asJSON(t.q),c:st.c-t.j,D:(BigInt(st.D)<<BigInt(t.k)).toString(),
    X:[...st.X.filter((_,i)=>!t.indices.includes(i)),asJSON(t.q)]
      .sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)
  }));
}
function expandedHorizon(st,H,scale,twiceK) {
  if(H<=BigInt(st.b)||!seedOK(st,H))return null;
  const rows=primeRows(st,H);
  const limits=[BigInt(st.b)+1n,...rows.filter(t=>t.q>BigInt(st.b)&&t.q<H).flatMap(t=>[t.q,t.q+1n]),H].sort((a,b)=>a<b?-1:a>b?1:0);
  let bad=-1,good=limits.length,accepted=null;
  while(bad+1<good) {
    const i=Math.floor((bad+good)/2),z=limits[i],e=mersenneExponent(z);
    const prices=charges(st,rows,z,H,scale);
    if(prices&&budget(st,twiceK,scale,z,H,e,prices)){
      good=i;accepted={z,H,e,prices};
    } else bad=i;
  }
  if(!accepted)return null;
  const {z,e,prices}=accepted;
  return {z:asJSON(z),H:asJSON(H),e,scale:asJSON(scale),rate:prices[0],costs:prices.slice(1),
    children:successors(st,rows,z)};
}
function search(st) {
  const early=previousRow(st);
  if(early||st.level<=0)return early;
  const twiceK=2n*K(st), gap=twiceK-BigInt(st.D);
  if(gap<=0n || (gap<<100n)<=twiceK)return null;
  const precision=max(24n,BigInt(ceilDiv(twiceK,gap).toString(2).length+23));
  const scale=1n<<precision;
  const H=max(1024n,max(4n*(BigInt(st.b)+1n),ceilDiv(128n*BigInt(st.X.length+st.c+1)*twiceK,gap)));
  for(const mult of [1n,16n,256n]){
    const w=expandedHorizon(st,H*mult,scale,twiceK);
    if(w)return w;
  }
  return null;
}
function nat(x){
  if(typeof x==="number"&&Number.isSafeInteger(x)&&x>=0)return BigInt(x);
  if(typeof x==="string"&&/^\d+$/.test(x))return BigInt(x);
  throw Error("Invalid natural number");
}
function smallPrime(n){
  if(n<2)return false;
  for(let p=2;p*p<=n;++p)if(n%p===0)return false;
  return true;
}
const mersenneChecks=new Map();
function mersennePrime(k){
  if(mersenneChecks.has(k))return mersenneChecks.get(k);
  if(!smallPrime(k))return false;
  if(k===2)return true;
  const modulus=(1n<<BigInt(k))-1n;
  let s=4n;
  for(let i=0;i<k-2;++i)s=(s*s-2n)%modulus;
  const yes=s===0n;mersenneChecks.set(k,yes);return yes;
}
function check(st,w) {
  if(!w||!Number.isSafeInteger(st.level)||st.level<=0||!Array.isArray(w.children))return false;
  const twiceK=2n*K(st),D=nat(st.D);
  if(w.terminal)return D>=twiceK&&w.children.length===0;
  if(nat(st.b)<2n||D>twiceK||w.costs.length!==st.X.length||!Number.isSafeInteger(w.e)||w.e<2||w.e>521)return false;
  const H=nat(w.H),z=nat(w.z),sc=nat(w.scale);
  if(H<2n||sc<1n||z<=nat(st.b))return false;
  for(const p of [w.rate,...w.costs])if(nat(p)*(H-1n)<2n*sc)return false;
  for(let k=0;k<w.e;++k){const q=(1n<<BigInt(k))-1n;
    if(q>=z&&!excluded.has(q)&&mersennePrime(k))return false;}
  const upper=H>=z-1n?H:z-1n;
  if(!seedOK(st,upper))return false;
  const all=primeRows(st,upper);
  for(const t of all){
    if(t.q<z||t.q>H||(t.j===0&&!t.indices.length))continue;
    const paid=t.indices.reduce((sum,i)=>sum+nat(w.costs[i]),BigInt(t.j)*nat(w.rate));
    if(paid*(t.q-1n)<2n*sc)return false;
  }
  if(!budget(st,twiceK,sc,z,H,w.e,[w.rate,...w.costs]))return false;
  return JSON.stringify(successors(st,all,z))===JSON.stringify(w.children);
}
module.exports={search,check};
