"use strict";

// Search exact historical 43-case states using a high horizon independent of
// the cutoff. Numeric inequalities use integer cross products. Strong-test
// survivors are retained in the finite certificate even if they are composite.
const {proposePrices} = require("./linear_prices.cjs");
const primeCache = new Map();
const excluded = new Set([23n, 137n, 547n]);
const min = (a,b) => a < b ? a : b;
const max = (a,b) => a > b ? a : b;
const asJSON = x => x <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(x) : x.toString();
const ceilDiv = (x,y) => (x+y-1n)/y;
function modPow(a,k,n) {
  let x=1n;
  while (k>0n) {
    if (k&1n) x=x*a%n;
    a=a*a%n;
    k>>=1n;
  }
  return x;
}
function possiblyPrime(n) {
  if (primeCache.has(n)) return primeCache.get(n);
  const yes = () => { primeCache.set(n,true); return true; };
  const no = () => { primeCache.set(n,false); return false; };
  if (n<2n) return no();
  for (const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n]) {
    if (n===p) return yes();
    if (n%p===0n) return no();
  }
  let d=n-1n, s=0;
  while ((d&1n)===0n) {d>>=1n; ++s;}
  for (const base of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]) {
    if (base % n === 0n) continue;
    let x=modPow(base,d,n);
    if (x===1n || x===n-1n) continue;
    let witness=true;
    for (let r=1;r<s;++r) {x=x*x%n; if(x===n-1n) {witness=false;break;}}
    if(witness)return no();
  }
  return yes();
}
function boundedSubsets(xs, cap) {
  const sets=[{product:1n,indices:[]}];
  xs.forEach((p,i)=>{
    const n=sets.length;
    for(let j=0;j<n;++j){
      const v=sets[j].product*p;
      if(v<=cap)sets.push({product:v,indices:[...sets[j].indices,i]});
    }
  });
  return sets;
}
function primeRows(st, H) {
  const parts=boundedSubsets(st.X.map(BigInt),(H+1n)/2n);
  const rows=[];
  for (const sub of parts) {
    let factor=sub.product;
    for(let j=0;j<=st.c;++j,factor*=3n) {
      for(let v=factor*2n,k=1;v<=H+1n;v*=2n,++k) {
        if(possiblyPrime(v-1n)) rows.push({q:v-1n,j,k,indices:sub.indices});
      }
    }
  }
  rows.sort((a,b)=>a.q<b.q?-1:a.q>b.q?1:0);
  return rows;
}
function seedOK(st,H) {
  for(const part of boundedSubsets(st.X.map(BigInt),(H+1n)/6n)) {
    let v=part.product*6n;
    for(let j=1;j<=st.c+1 && v<=H+1n;++j,v*=3n) {
      const q=v-1n;
      if(q>BigInt(st.b) && (q&2097151n)===1n && possiblyPrime(q))return false;
    }
  }
  return true;
}
function mersenneExponent(z) {
  for(const e of [2,3,5,7,13,17,19,31,61,89,107,127,521]) {
    if((1n<<BigInt(e))-1n>=z) return e;
  }
  throw Error("Unrepresented Mersenne cutoff");
}
function K(st) {return st.X.reduce((a,f)=>a*BigInt(f),3n**BigInt(st.c+1));}
function budget(st,twiceK,scale,z,H,e,prices) {
  const sum=BigInt(st.c)*BigInt(prices[0])+prices.slice(1).reduce((a,b)=>a+BigInt(b),0n);
  const tail=3n*((1n<<BigInt(e))-2n);
  const base=max(2097153n,min(H,6n*z-1n));
  const eps=1n<<100n, den=base*tail*scale*eps;
  return (den/base+8n*(den/tail)+sum*(den/scale)+den/eps)*twiceK <
    (twiceK-BigInt(st.D))*den;
}
function charges(st,rows,z,H,scale) {
  // The LP proposes a dyadic vector. All accepted prices get rechecked below.
  const data=rows.filter(t=>t.q>=z).map(t=>({...t,q:Number(t.q)}));
  const p=proposePrices(st,Number(z),Number(H),data,Number(scale));
  if (!p || p.some(q=>!Number.isSafeInteger(q)||BigInt(q)*(H-1n)<2n*scale)) return null;
  for(const t of rows){
    if(t.q<z || (t.j===0&&!t.indices.length))continue;
    const paid=t.indices.reduce((n,i)=>n+BigInt(p[i+1]),BigInt(t.j)*BigInt(p[0]));
    if(paid*(t.q-1n)<2n*scale)return null;
  }
  return p;
}
function successors(st,rows,z) {
  return rows.filter(t=>BigInt(st.b)<t.q&&t.q<z&&!excluded.has(t.q)).map(t=>({
    level:st.level-1,b:asJSON(t.q),c:st.c-t.j,D:(BigInt(st.D)<<BigInt(t.k)).toString(),
    X:[...st.X.filter((_,i)=>!t.indices.includes(i)),asJSON(t.q)]
      .sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)
  }));
}
function fixedHorizon(st,H,scale,twiceK) {
  if(H<=BigInt(st.b)||!seedOK(st,H))return null;
  const rows=primeRows(st,H);
  const limits=[BigInt(st.b)+1n,...rows.filter(t=>t.q>BigInt(st.b)&&t.q<H).map(t=>t.q+1n)];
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
function findRow(st) {
  if(st.level<=0)return null;
  const twiceK=2n*K(st), difference=twiceK-BigInt(st.D);
  if(difference<=0n)return {terminal:true,children:[]};
  if((difference<<100n)<=twiceK)return null;
  const precision=max(24n,BigInt(ceilDiv(twiceK,difference).toString(2).length+23));
  const scale=1n<<precision;
  const width=BigInt(st.X.length+st.c+1);
  const horizon=max(1024n,max(4n*(BigInt(st.b)+1n),ceilDiv(128n*width*twiceK,difference)));
  return fixedHorizon(st,horizon,scale,twiceK) ||
    fixedHorizon(st,horizon*16n,scale,twiceK);
}
module.exports={findRow,fixedHorizon,primeRows,charges,seedOK,possiblyPrime,K,budget};
