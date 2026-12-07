"use strict";
function g(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
function pow(a,k,m){let r=1n;for(;k;k >>= 1n){if(k&1n)r=r*a%m; a=a*a%m}return r;}
const A=13313n,B=39937n,F=1238926361552897n,P=93461639715357977769163558199606896584051237541638188580280321n,x=10321n,Y=2n**3328n+1n, NA=(A**64n+1n)/2n, NB=(B**64n+1n)/2n,C=Y/((2n**256n+1n)*A*B);
function testi(p,n){const b=n.toString(2).length;let q=p%n;for(let i=0;i<b;i++)q=q*q%n;return [g(q+n-1n,n).toString(), g(p,n).toString(),q.toString()];}
function minus3(p,b){return (p-1n)%(1n<<BigInt(b))===0n?pow(p-3n,(p-1n)/(1n<<BigInt(b)),p).toString() : null;}
function fact(n){let r=n,f=[];for(let p=2;p*p<=r;p+=(p===2?1:2)){if(r%p===0){let e=0;while(r%p===0){r/=p;e++;}f.push([p,e]);}}if(r>1)f.push([r,1]);return f;}
function order(base,p,fac){const m=BigInt(p);let d=BigInt(p-1);for(const [lp,e] of fac){const l=BigInt(lp);while(d%l===0n && pow(base,d/l,m)===1n)d/=l;}return Number(d);}
function odd(n){while(n%2===0)n/=2;return n;}
function valuation(n){let i=0;while(n%2===0){n/=2;i++;}return i;}
function eligibility(t,s,p){const fac=fact(p-1),b=order(t,p,fac),z=order(BigInt(p-3),p,fac);const match=odd(b)===odd(z)&&valuation(z)<=Math.max(valuation(b)-s,0);return {p,b,z,match};}
const rows=[[3967,8191,19423,79873,131071,524287,852031,1048447,1039917313,137422045183,141928988671,1099376361463],[3967,8191,19423,79873,131071,524287,852031,1048447,1039917313,83752751101,397156531711,1451917058047],[3967,8191,19423,79873,131071,524287,852031,1048447,1039917313,83752751101,397156531711,1167320809471]];
function proof(row) {
  const core=[3,5,7,19,31,223,607],low=[...core,...row];
  const tips=low.filter(q=>!low.some(p=>(p+1)%q===0));
  const factors=tips.map(q=>({q,minusOne:fact(q-1)}));
  for(const {q,minusOne} of factors){
    const product=minusOne.reduce((p,[r,e])=>p*BigInt(r)**BigInt(e),1n);
    if(product!==BigInt(q-1))throw Error("bad factorization");
  }
  const primary=[F,P].map((t,i)=>tips.map(p=>eligibility(t,[3,9][i],p)));
  const possible=tips.filter((p,i)=>primary.some(o=>o[i].match));
  const possibleProduct=possible.reduce((v,p)=>v*BigInt(p),1n);
  const bits=possibleProduct.toString(2).length;
  const lowValuations=low.map(q=>[q,valuation(q+1)]);
  const lowSum=lowValuations.reduce((v,term)=>v+term[1],0);
  const boundOther=5+9+bits-1+22+26+lowSum;
  const cap=boundOther+3000;
  if(cap>=3329)throw Error("failed to contradict lower binary valuation");
  return {prefix:row,factors,ordersF:primary[0],ordersP:primary[1],possible,
    possibleProduct:String(possibleProduct),bits,lowValuations,lowSum,boundOther,cap};
}
if(C.toString(2).length!==3044)throw Error("unexpected C bit length");
const result={Cbits:C.toString(2).length,primeFloorExponent:43,spareValuationFloorCap:3000,
  records:rows.map(proof)};
console.log(JSON.stringify(result,null,2));
