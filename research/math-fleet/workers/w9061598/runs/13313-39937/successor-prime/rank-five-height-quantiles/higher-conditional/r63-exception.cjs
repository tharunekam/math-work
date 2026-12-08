"use strict";
const assert=require("node:assert/strict");
const {enumerateNames}=require("./frontier-three.cjs");
const knownHeights=(low,end,factor,min)=>{
  const step=39936n,r=min+(13313n-min%step+step)%step,T=(1n<<BigInt(end))-1n;
  const H=1n<<400n,P=(1n<<75n)-1n,V=(1n<<163n)-1n;
  let u=4194304n,d=4196191n;
  for(const q of low.map(BigInt)){u*=q+1n;d*=q;}
  if(factor){const q=BigInt(factor)*r-1n;assert(q<T);u*=q+1n;d*=q;}
  const k=32-low.length-1-5-(factor?1:0);
  u*=(H+1n)**5n*(r*r+1n)*(P+1n)**5n*(V+1n)*(T+1n)**BigInt(k);
  d*=H**5n*r*r*P**5n*V*T**BigInt(k);
  return u>=d;
};
function zeroAfterFirst(low,tips,alphabet){
 const min=1n<<63n;
 assert.equal(low.length,19);
 assert(tips.every(q=>BigInt(q)>1024n));
 // A direct coefficient containing another odd supplier is at least 4*1025;
 // the plain coefficients jump from 256 to 1024. Thus the absence of all
 // residual-dependent vertices below T72 persists through T73.
 assert(256n*((1n<<64n)-1n)-1n < (1n<<72n)-1n);
 assert(1024n*min-1n >= (1n<<73n)-1n);
 assert(!knownHeights(low,73,null,min));
 const branches=enumerateNames(tips,72,73,2);
 assert.deepEqual(branches.map(q=>q.q),["6110407229750188834687","6175656970629695995903","6235918439663884304383"]);
 for(const q of branches){
   assert(alphabet.has(q.q));
   assert(!knownHeights([...low,q.q],73,null,min));
   assert(q.descendants.every(z=>alphabet.has(z.q)));
 }
}
function exceptionalOne(low){
 const min=1n<<63n,cut=14208658128156064770n;
 assert.equal(low.length,18);
 assert(!knownHeights(low,72,null,min));
 assert(!knownHeights(low,72,16,min)); // every possible other direct root is larger
 assert(knownHeights(low,72,4,cut-1n));
 assert(!knownHeights(low,72,4,cut));
 return cut;
}
module.exports={knownHeights,exceptionalOne,zeroAfterFirst};
