"use strict";
function logBounds(){
 const scale=1n<<88n,cache=new Map();
 function raw(a,b){
   const x=a-b,y=a+b;
   let top=x,bottom=y,low=0n;
   for(let j=1;j<=69;j+=2){low+=2n*scale*top/(BigInt(j)*bottom);top*=x*x;bottom*=y*y;}
   return [low,low+36n];
 }
 const two=raw(2n,1n);
 function calc(a){
   if(a<=0n)throw Error("logarithm domain");
   if(cache.has(a))return cache.get(a);
   const e=BigInt(a.toString(2).length-1);
   const b=raw(a,1n<<e),out=[e*two[0]+b[0],e*two[1]+b[1]];
   cache.set(a,out);return out;
 }
 return {scale,calc};
}
function verify(rows,packets){
 const {scale,calc}=logBounds();
 let passed=0,strictlyNew=0,least=null,firstBands=[];
 for(const packet of packets){
  const row=rows.find(r=>r.n===packet.n),n=row.n,P=BigInt(row.naturalPermanent),c=row.occupancyNumerators.map(BigInt);
  if(c.reduce((a,b)=>a+b)!==BigInt(n)*P)throw Error("bad occupancies");
  let I=1n,J=0n;for(let k=2;k<=n;k++)[I,J]=[J,BigInt(k-1)*(I+J)];
  function bound(distances,k,h){
   const K=BigInt(k),H=BigInt(h),M=BigInt(n-1),free=H-K;
   const s=c.map((v,i)=>K*M*v+free*2n*P*BigInt(n-1-i));
   const by=s.map((_,i)=>i).sort((i,j)=>s[i]>s[j]?-1:s[i]<s[j]?1:i-j);
   const f=Array(n-1).fill(0);let label=1;
   for(const d of distances){if(d<=0||d>=n||f[d-1])throw Error("invalid prefix");f[d-1]=label++;}
   for(const i of by)if(!f[i])f[i]=label++;
   const lj=calc(J),lp=calc(P);
   let low=free*P*M*(lj[0]-lp[1]),high=free*P*M*(lj[1]-lp[0]);
   for(let i=0;i<n-1;i++){
     const t=calc(BigInt(f[i])),d=calc(BigInt(i+1));
     low+=s[i]*t[0]-K*M*c[i]*d[1];
     high+=s[i]*t[1]-K*M*c[i]*d[0];
   }
   return {low,high,den:H*P*M*scale};
  }
  for(const q of packet.newCuts){
   const {distances,naturalNumerator:k,denominator:h}=q;
   const v=bound(distances,k,h);if(v.low<=0n)throw Error("unproved mixed cut");
   passed++;
   if(bound(distances,0,1).high<=0n&&bound(distances,1,1).high<=0n)strictlyNew++;
   const score=v.low*1000000000000n/v.den;
   if(least===null||score<least)least=score;
   if(distances.length===1)firstBands.push({n,firstDistance:distances[0],logLowerTrillionths:String(score)});
  }
 }
 return {passed,strictlyNew,leastPositiveLogLowerTrillionths:String(least),firstBands};
}
module.exports={verify};
if(require.main===module){
 const fs=require("node:fs");const rows=[...require("./natural-occupancy-21-36.json"),...require("./natural-occupancy-37-54.json")];
 console.log(JSON.stringify(verify(rows,JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
}
