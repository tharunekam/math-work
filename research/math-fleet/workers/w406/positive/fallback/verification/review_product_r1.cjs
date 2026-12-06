"use strict";
const Q = 1n << 24n;
const rate = 176603;
const nodes = [
  {b:43,c:2,D:16777216,X:[13,19,31,43],z:128,H:512,e:13,cost:f=>f===19?223697:65665},
  {b:113,c:1,D:33554432,X:[13,31,43,113],z:114,H:912,e:7,cost:()=>36833},
  {b:127,c:2,D:2147483648,X:[13,19,31,43,127],z:128,H:1024,e:13,cost:f=>f===19?223697:f===31?33894:32801}
];
function prime(n) {
  if (n < 2) return false;
  for (let d=2; d*d<=n; d++) if (n%d===0) return false;
  return true;
}
function gcd(a,b) { return b===0n ? (a<0n ? -a : a) : gcd(b,a%b); }
function add(x,y) {
  const u=x[0]*y[1]+y[0]*x[1], v=x[1]*y[1], common=gcd(u,v);
  return [u/common,v/common];
}
function check(ok,clause) { if (!ok) throw Error(clause); }
function verify(n) {
  const {b,c,D,X,z,H,e,cost}=n, prod=A=>A.reduce((v,p)=>v*p,1);
  const K=BigInt(3**(c+1)*prod(X)), allowed=new Set([23,137,547]);
  check(e>=2 && H>=2 && BigInt(D)<=2n*K, "cut or affine bound");
  for (const h of [rate,...X.map(cost)]) check(2n*Q<=BigInt((H-1)*h), "base price");
  for (let k=0;k<e;k++) { const q=2**k-1; check(q<z || !prime(q) || allowed.has(q),"Mersenne exclusion"); }
  let residuePremises=0,priceChecks=0;
  const children=[];
  for (let m=0;m<2**X.length;m++) {
    const U=X.filter((f,i)=>Boolean(m&(1<<i))), P=prod(U);
    const price=U.reduce((v,f)=>v+cost(f),0);
    for(let j=1;j<c+2;j++){
      const q=2*3**j*P-1;
      if(Math.min(b+1,z)<=q && q<=Math.max(z-1,H) && q%2097152===1){
        residuePremises++;check(!prime(q),"special residue");
      }
    }
    for(let k=1;k<=Math.floor(Math.log2(H+1));k++) for(let j=0;j<=c;j++) {
      const q=2**k*3**j*P-1;
      if(z<=q && q<=H && (j!==0||U.length) && prime(q)){
        priceChecks++;check(2n*Q<=BigInt(q-1)*BigInt(j*rate+price),"prime price "+q);
      }
      if(k<=Math.floor(Math.log2(z+1)) && b<q && q<z && prime(q) && !allowed.has(q)){
        children.push({b:q,c:c-j,D:D*2**k,X:[...X.filter(f=>!U.includes(f)),q].sort((x,y)=>x-y)});
      }
    }
  }
  const signedTerms=[[1n,1n],[-BigInt(D),2n*K],[-1n,1n<<100n],
    [-1n,BigInt(Math.max(2097153,Math.min(H,6*z-1)))],[-8n,3n*((1n<<BigInt(e))-2n)],
    [-BigInt(c*rate+X.reduce((v,f)=>v+cost(f),0)),Q]];
  const margin=signedTerms.reduce(add,[0n,1n]);check(margin[0]>0n,"strict tail");
  children.sort((x,y)=>x.b-y.b);
  return {b,c,D,X,z,H,e,K:String(K),residue_premises:residuePremises,priced_prime_cases:priceChecks,
    strict_positive_margin:margin.map(String),children};
}
const results=nodes.map(verify);
check(JSON.stringify(results[0].children.map(x=>x.b))===JSON.stringify([47,61,71,103,113,127]),"six children");
check(results[1].children.length===0 && results[2].children.length===0,"terminal witnesses");
module.exports={results};
if(require.main===module) process.stdout.write(JSON.stringify(results,null,2)+"\n");
