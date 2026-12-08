"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function bits(x){return x.toString(2).length;}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function scalar(t,e,n){
 let x=2n,y=t;
 for(const bit of e.toString(2)){
   const cross=(x*y-t)%n;
   if(bit==="0"){x=(x*x-2n)%n;y=cross;}
   else{x=cross;y=(y*y-2n)%n;}
 }
 return (x+n)%n;
}
function quadratic(t,e,n){
 let a=0n,b=1n;
 for(const bit of e.toString(2)){
   const aa=a*a%n,ab=a*b%n,bb=b*b%n,c=(t*aa+2n*ab)%n,d=(bb-aa)%n;
   if(bit==="1"){a=(t*c+d)%n;b=-c;}else{a=c;b=d;}
 }
 return ((t*a+2n*b)%n+n)%n;
}
function fullUniverse(labels,previous){
  const old=new Set(previous.pool),pool=[...new Set([...old,...labels])].map(BigInt).sort((a,b)=>a<b?-1:1);
  const added=pool.filter(x=>!old.has(String(x))),D=pool.reduce((a,b)=>a*b,1n);
  if(pool.some(q=>gcd(D/q,q)!==1n))throw Error("pool moduli must be pairwise coprime");
  const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),fixed=[];
  const maximum=(39937n**64n+1n)/2n+1n;
  let degree=0;while(added[0]**BigInt(degree)<=maximum)degree++;
  const extension=added.reduce((x,y)=>x*y,1n)**BigInt(degree);
  for(const row of previous.fixed){const N=(BigInt(row.base)**64n+1n)/2n;
    const u=scalar(BigInt(row.residue),extension,N),v=quadratic(BigInt(row.residue),extension,N);
    if(u!==v)throw Error("independent fixed Lucas lifts disagree");
    fixed.push({base:row.base,residue:String(u),gcd:String(gcd(u-2n,N)),poolGcd:String(gcd(D,N))});
  }
  function pow(a,e,n){let v=1n;while(e){if(e&1n)v=v*a%n;a=a*a%n;e>>=1n}return v}
  const variables=previous.variables.map((oldRow,i)=>{
    const b=BigInt(oldRow.base),L=BigInt(bits(D)),positive=[];let terminal=1n;
    for(const q of pool){const a=b%q;if(pow(a,q-1n,q)!==1n)throw Error("unproved local exponent");
      const r=pow(a,pow(2n,L,q-1n),q),d=gcd(q,r-1n);
      if(d!==1n){terminal*=d;positive.push({q:String(q),gcd:String(d)})}
    }
    const small=[];for(let k=[3,9][i];;k++){const t=(b**(2n**BigInt(k))+3n)/4n;
      if(t>D){small.push({k,larger:true});break}const g=gcd(t,D);small.push({k,gcd:String(g),outsideBits:bits(t/g),outsideCofactor:String(t/g)});
    }
    return {base:oldRow.base,terminalGcd:String(terminal),positive,small};
  });
  const weight=p=>{let x=p+1n,v=0;while(!(x&1n)){x>>=1n;v++}return v+bits(p)};
  const weights=labels.map(x=>({p:x,weight:weight(BigInt(x))})).sort((a,b)=>b.weight-a.weight||Number(a.p)-Number(b.p));
  const cap=[],base=previous.maximum.sum+989;let sum=0;
  for(let k=0;k<=30;k++){if(k>0)sum+=weights[k-1].weight;cap.push({additional:k,lowPrimes:21+k,support:45+k,upper:base+sum,contradicts:base+sum<3329});}
  const separates=gcd(D,C)===1n&&fixed.every(x=>x.gcd==="1"&&x.poolGcd==="1")&&variables.every((v,i)=>v.terminalGcd===["15","105"][i]&&v.small.every(s=>s.larger||s.outsideBits>1));
  return {labels:labels.length,previousPool:old.size,total:pool.length,added:added.length,poolBits:bits(D),residualGcd:String(gcd(D,C)),degree,extensionBits:bits(extension),fixed,variables,separates,weights:weights.slice(0,32),cap};
}
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const out=fullUniverse(read("pool-50.json").labels,read("../rank-five-21-regular/complete.json"));
if(require.main===module)assert.deepEqual(out,read("separation.json"));
module.exports={fullUniverse};
