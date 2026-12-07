"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
function dyadicCofactorSurvey(N, b, m) {
 const M=1n<<BigInt(m), u=M-N%M, d0=b-2n;
 if(M%b || (N&1n)!==1n || d0<=0n)throw Error("invalid inputs");
 const boundK=(N*(d0+1n)+2n*d0*u)/(d0*u*M);
 if(boundK>BigInt(Number.MAX_SAFE_INTEGER))throw Error("unsafe finite range");
 let cofactorTests=0,eligibleK=0;const hits=[];
 for(let k=1;k<=Number(boundK);k++){
   const t=M*BigInt(k)-1n,least=(-N%t+t)%t,pMax=N/(d0*t-1n);
   // p is congruent to -N modulo t and to N modulo b, while t is -1 modulo b.
   const j0=(least-N%b+b)%b;
   let p=least+j0*t;
   if(p===0n)p+=b*t;
   if(p>pMax)continue;
   eligibleK++;
   for(;p<=pMax;p+=b*t){
     cofactorTests++;
     if(N%p)continue;
     const q=N/p;if(q%b===1n && (q+1n)%t===0n)
       hits.push({k,t:String(t),p:String(p),q:String(q)});
   }
 }
 return {m,b:String(b),d0:String(d0),leastZ:String(u),maxK:Number(boundK),eligibleK,cofactorTests,hits};
}

const cases=JSON.parse(fs.readFileSync(path.join(__dirname,"dyadic-cofactor-survey.json"),"utf8"));
const fixed=[(13313n**64n+1n)/2n,(39937n**64n+1n)/2n,(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n)];
for(const [i,N] of fixed.entries()){
 const x=cases.fixed[i],z=dyadicCofactorSurvey(N,BigInt(x.b),x.m);
 assert.deepEqual(z,x);assert.deepEqual(z.hits,[]);
 console.log(x.m-1,"upper valuation bound;",x.maxK,"multipliers;",x.cofactorTests,"cofactor divisions");
}
let tested=0,matched=0;
for(const b of [8n,16n])for(const m of [4,5,6])for(let n=3n;n<=1100n;n+=2n){
 const direct=[],actual=dyadicCofactorSurvey(n,b,m).hits.map(x=>x.p+"-"+x.t).sort();
 for(let p=1n;p<=n;p+=2n){
  if(n%p)continue;const q=n/p;if(q%b!==1n)continue;
  for(let t=(1n<<BigInt(m))-1n;t<=q+1n;t+=1n<<BigInt(m))if((q+1n)%t===0n)direct.push(String(p)+"-"+String(t));
 }
 assert.deepEqual(actual,direct.sort());tested++;matched+=actual.length;
}
assert.deepEqual({cases:tested,hits:matched},cases.calibration);
