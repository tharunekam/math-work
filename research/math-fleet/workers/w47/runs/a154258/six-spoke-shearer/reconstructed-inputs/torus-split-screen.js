"use strict";
function traceFib(bits,p){let a=0n,b=1n;for(const bit of bits){const c=a*(2n*b-a)%p,d=(a*a+b*b)%p;
 if(bit===0){a=c;b=d;}else{a=d;b=(c+d)%p;}}return (2n*b-a)%p;}
function traceLucas(bits,p){let a=2n,b=1n,s=1n;for(const bit of bits){const cross=(a*b-s)%p;
 if(bit===0){a=(a*a-2n*s)%p;b=cross;s=1n;}else{a=cross;b=(b*b+2n*s)%p;s=-1n;}}return a%p;}
function trial(n){for(let q=2;q*q<=n;q++)if(n%q===0)return false;return n>=2;}
function exactSplit(support,mode,B,reverse){const n=mode*support.reduce((a,b)=>a*b,1),qs=mode===3?[3,...support]:support;
 if(B%2||!Number.isSafeInteger(B*n+1))throw Error("split cutoff");
 const bits=x=>Array.from(x.toString(2),Number),full=bits(n),proper=qs.map(q=>bits(n/q)),hits=[];
 const test=reverse?traceLucas:traceFib,small=reverse?[3,7,11,13,17,19]:[3,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97];
 for(let j=1;j<=B/2;j++){const k=reverse?B/2+1-j:j,p=2*k*n+1;
  if((p%5!==1&&p%5!==4)||small.some(q=>p!==q&&p%q===0))continue;
  const m=BigInt(p);if(test(full,m)===0n&&proper.every(t=>test(t,m)!==0n)&&trial(p))hits.push(p);
 }return hits.sort((a,b)=>a-b);}
function splitScreen(B){const P=[7,11,13,17,19,23,29,31],groups=[];
 for(let mask=1;mask<256;mask++){const support=P.filter((q,i)=>mask&(1<<i));if(support.length<2||support.length>6)continue;
  const modes=[1,3].map(mode=>{const hits=exactSplit(support,mode,B,false),other=exactSplit(support,mode,B,true);
   if(JSON.stringify(hits)!==JSON.stringify(other))throw Error("two split screens disagree");return {mode,lower:B*mode*support.reduce((a,b)=>a*b,1),hits};});
  groups.push({support,modes});}
 return {multiplier:B,groups};}
module.exports={splitScreen,exactSplit};
if(require.main===module){const path=require("node:path"),fs=require("node:fs"),v=JSON.parse(fs.readFileSync(path.join(__dirname,"torus-split-16384.json"),"utf8"));
 if(JSON.stringify(splitScreen(v.multiplier))!==JSON.stringify(v))throw Error("split prime census");console.log(v.groups.length);}
