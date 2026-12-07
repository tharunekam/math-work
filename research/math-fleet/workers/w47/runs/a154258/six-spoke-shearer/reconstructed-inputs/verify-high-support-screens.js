"use strict";
const fs=require("node:fs");
function screenHighSupport(S,mode,J,limit=8191,start=1){
 const n=S.reduce((v,q)=>v*q,mode),H=2*n,phi=S.reduce((v,q)=>v*(q-1),mode===3?2:1);
 if(!Number.isSafeInteger(H*(J+1)+1)||start<1||J<start||H+1<=limit)throw Error("arithmetic range");
 const mark=new Uint8Array(J-start+1),sieve=new Uint8Array(limit+1);
 function inv(a,p){let x=p,y=a,b=0,c=1;while(y){const q=Math.floor(x/y);[x,y]=[y,x%y];[b,c]=[c,b-q*c]}if(x!==1)throw Error("gcd");return (b%p+p)%p}
 for(let p=2;p<=limit;p++)if(!sieve[p]){
   if(p*p<=limit)for(let k=p*p;k<=limit;k+=p)sieve[k]=1;
   if(H%p===0)continue;const rem=(p-inv(H%p,p))%p,first=start+((rem-start)%p+p)%p;
   for(let idx=first;idx<=J;idx+=p)mark[idx-start]=1;
 }
 const bits=n.toString(2),hits=[];let tested=0;
 for(let k=start;k<=J;k++){
   if(mark[k-start])continue;const q=H*k+1;if(q%5!==1&&q%5!==4)continue;
   const p=BigInt(q);let a=0n,b=1n;
   for(const bit of bits){const c=a*((2n*b-a+p)%p)%p,d=(a*a+b*b)%p;if(bit==="1"){a=d;b=(c+d)%p}else{a=c;b=d}}
   if((2n*b-a)%p===0n)hits.push(String(q));tested++;
 }
 return {S,mode,n,H,phi,start,end:J,sieve_limit:limit,tested,lucas_hits:hits};
}
function highCap(S,mode,J,hits){
 const n=S.reduce((v,q)=>v*q,mode),phi=S.reduce((v,q)=>v*(q-1),mode===3?2:1);
 const T=BigInt(2*n*(J+1)+1),den=65536n,ex=BigInt((T**den).toString(2).length-1);
 const A=69425n,B=100000n;
 const tail=Number(((B+A*BigInt(phi))*den-1n)/(B*ex));
 return {tail:String(T),log_numerator:String(ex),log_denominator:String(den),tail_max_factors:tail,cap:hits.length+tail};
}
function auditHighSupport(z) {
 const {S,mode,start,end,sieve_limit}=z,N=S.reduce((t,q)=>t*q,mode),H=2*N;
 const composite=new Uint8Array(end-start+1);
 function isSmallPrime(k){for(let t=2;t*t<=k;t++)if(k%t===0)return false;return true}
 function pow(a,k,m){let r=1;while(k){if(k%2)r=r*a%m;a=a*a%m;k=Math.floor(k/2)}return r}
 for(let ell=3;ell<=sieve_limit;ell+=2){
  if(!isSmallPrime(ell)||H%ell===0)continue;
  const first=((ell-pow(H%ell,ell-2,ell))-(start%ell)+ell)%ell;
  for(let k=first;k<composite.length;k+=ell)composite[k]=1;
 }
 const bits=N.toString(2),out=[];let tested=0;
 for(let k=start;k<=end;k++){
  const q=H*k+1;if(composite[k-start]||!(q%5===1||q%5===4))continue;
  const p=BigInt(q);let u=2n,v=1n,sg=1n;
  for(const bit of bits){const t=(u*v-sg)%p;if(bit==="1"){u=t;v=(v*v+2n*sg)%p;sg=-1n}else{u=(u*u-2n*sg)%p;v=t;sg=1n}}
  if(u%p===0n)out.push(String(q));tested++;
 }
 if(z.n!==N||z.H!==H||z.tested!==tested||JSON.stringify(z.lucas_hits)!==JSON.stringify(out))throw Error("independent Lucas scan disagreed");
 return tested;
}
function checkLogBound(){
 function fib(n){if(n===0)return [0n,1n];const [a,b]=fib(Math.floor(n/2)),c=a*(2n*b-a),d=a*a+b*b;return n%2?[d,c+d]:[c,d]}
 const [a,b]=fib(100000);if(2n*b-a>=2n**69425n)throw Error("golden ratio bound");
}
function verify(row){
 checkLogBound();const rec=screenHighSupport(row.S,row.mode,row.end,row.sieve_limit,row.start),logged=highCap(row.S,row.mode,row.end,row.lucas_hits);
 if(row.start!==1||Object.keys(rec).some(k=>JSON.stringify(rec[k])!==JSON.stringify(row[k]))||Object.keys(logged).some(k=>logged[k]!==row[k]))throw Error("mismatched residue screen");
 auditHighSupport(row);return row.cap;
}
module.exports={screenHighSupport,highCap,auditHighSupport,verify};
if(require.main===module)for(const file of process.argv.slice(2))for(const row of JSON.parse(fs.readFileSync(file,"utf8")))console.log(row.S.join(",")+" "+row.mode+" "+verify(row));
