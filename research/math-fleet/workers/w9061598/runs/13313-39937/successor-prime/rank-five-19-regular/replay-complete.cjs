"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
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
function aggregate(rows,previous){
 rows=[...rows].sort((a,b)=>a.lowSeed-b.lowSeed);
 let end=0,fullProfiles=0,max=null,statistics={},boundaries={};
 const old=new Set(previous.pool),all=new Set(old);
 for(const r of rows){
   if(r.lowSeed!==end||r.highSeedExclusive<=end||r.goal!==19||r.limitExclusive!==2**50-1)throw Error("missing/incorrect seed row");
   end=r.highSeedExclusive;fullProfiles+=r.fullRows;
   if(r.fullRows!==r.stats.full)throw Error("wrong terminal counter");
   for(const [k,v] of Object.entries(r.stats))statistics[k]=(statistics[k]||0)+v;
   for(const [k,v] of Object.entries(r.boundary))boundaries[k]=(boundaries[k]||0)+v;
   if(!max||r.maximum.sum>max.sum)max=r.maximum;
   for(const x of r.pool)all.add(x);
 }
 if(end!==169)throw Error("incomplete seed intervals");
 const pool=[...all].map(BigInt).sort((a,b)=>a<b?-1:a>b?1:0),added=pool.filter(x=>!old.has(String(x)));
 const D=pool.reduce((x,y)=>x*y,1n),C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 const limit=(39937n**64n+1n)/2n+1n;
 let degree=0;if(added.length)while(added[0]**BigInt(degree)<=limit)degree++;
 const extension=added.reduce((x,y)=>x*y,1n)**BigInt(degree),fixed=[];
 for(const row of previous.fixed){
   const N=(BigInt(row.base)**64n+1n)/2n,u=scalar(BigInt(row.residue),extension,N),v=quadratic(BigInt(row.residue),extension,N);
   if(u!==v)throw Error("independent recurrences disagree");
   fixed.push({base:row.base,residue:String(u),gcd:String(gcd(u-2n,N)),poolGcd:String(gcd(D,N))});
 }
 const variables=[];
 for(const [i,oldv] of previous.variable.entries()){
   const b=BigInt(oldv.base);let v=b%D;
   for(let e=0;e<bits(D);e++)v=v*v%D;
   const terminalGcd=String(gcd(D,v-1n)),small=[];
   for(let k=[3,9][i];;k++){
     const t=(b**(2n**BigInt(k))+3n)/4n;
     if(t>D){small.push({k,larger:true});break;}
     const d=gcd(t,D);small.push({k,gcd:String(d),outsideCofactor:String(t/d),outsideBits:bits(t/d)});
   }
   variables.push({base:oldv.base,terminalGcd,small});
 }
 const separates=gcd(D,C)===1n&&fixed.every(x=>x.gcd==="1"&&x.poolGcd==="1")&&
   variables.every((x,i)=>x.terminalGcd===["15","105"][i]&&x.small.every(y=>y.larger||BigInt(y.outsideCofactor)>1n));
 return {seedCount:end,fullProfiles,statistics,boundaries,oldPool:old.size,pool:pool.map(String),added:added.map(String),
   poolBits:bits(D),coverExponentPerAddedPrime:degree,additionalExponentBits:bits(extension),residualGcd:String(gcd(D,C)),
   fixed,variables,maximum:max,separates,conditionalCap:max.sum+989,required:3329,
   fullNamedProfilesExcludedAt43:separates&&max.sum+989<3329};
}
module.exports={aggregate};
if(require.main===module){
 const files=fs.readdirSync(__dirname).filter(x=>/^range-\d{3}-\d{3}\.json$/.test(x));
 const a=aggregate(files.map(read),read("../rank-five-17-regular.json")),b=read("complete.json");
 assert.deepEqual(a,b);
 console.log(a.fullProfiles,"ordinary 19-entry profiles;",a.conditionalCap,"versus",a.required);
}
