"use strict";
function mod(a,m){const r=a%m;return r<0n?r+m:r;}
function pow(a,b,m){let v=1n;while(b){if(b&1n)v=v*a%m;a=a*a%m;b>>=1n;}return v;}
function inverse(a,m){
 let r=m,s=mod(a,m),u=0n,v=1n;while(s){const k=r/s;[r,s]=[s,r-k*s];[u,v]=[v,u-k*v];}
 if(r!==1n)throw Error("noncoprime CRT");return mod(u,m);
}
function rootsAtPrime(p){
 let b=2n;while(pow(b,(p-1n)/2n,p)!==p-1n)b++;
 const u=pow(b,(p-1n)/8n,p),roots=[1n,3n,5n,7n].map(k=>pow(u,k,p));
 if(new Set(roots).size!==4||roots.some(x=>pow(x,4n,p)!==p-1n))throw Error("quartic roots");
 return roots;
}
function run(records){
 return records.map(({d,A,factors,orderFactors})=>{
  const a=BigInt(A),rad=orderFactors.reduce((v,[l,h])=>v*BigInt(l)**BigInt(Math.ceil(h/4)),1n);
  if(factors.some(([,e])=>e!==1)||factors.reduce((v,[p])=>v*BigInt(p),1n)!==a)throw Error("factorization");
  let residues=[0n];
  for(const [str] of factors){
   const p=BigInt(str),m=a/p,ei=m*inverse(m,p);
   residues=residues.flatMap(r=>rootsAtPrime(p).map(x=>mod(r+x*ei,a)));
  }
  const period=6n*rad*a,classes=[];
  for(const r of residues){
   const t=r*inverse(rad,a)%a;
   for(const h of [1n,5n])classes.push(rad*(t+a*mod((h-t)*inverse(a,6n),6n)));
  }
  classes.sort((x,y)=>x<y?-1:x>y?1:0);
  if(classes.length!==512||new Set(classes).size!==512||classes.some(k=>k<=0n||k>=period||k%2n!==1n||k%3n===0n||k%rad||k**4n%a!==a-1n))throw Error("CRT cover");
  const periods=d===1519?1024:32;
  let checked=0,success=[];
  for(let j=0n;j<BigInt(periods);j++)for(const r of classes){
   const k=r+j*period,N=k**4n+1n;
   if(pow(3n,BigInt(d),N)===1n)success.push(String(k));checked++;
  }
  return {d,A,parameterDivisor:String(rad),period:String(period),residues:classes.map(String),
   blocks:periods,firstPossibleResidue:String(classes[0]),checked,success,
   nextCandidate:String(BigInt(periods)*period+classes[0]),rootVerdict:null};
 });
}
module.exports={run};
if(require.main===module){const rows=require("./proper-parts.json");console.log(JSON.stringify(run(rows),null,2));}
