"use strict";
function logInt(z){
 const bit=z.toString(2).length;
 return Math.log(Number(z>>BigInt(Math.max(0,bit-50))))+Math.max(0,bit-50)*Math.LN2;
}
function derangement(n){let a=1n,b=0n;for(let k=2;k<=n;k++){[a,b]=[b,BigInt(k-1)*(a+b)];}return b;}
function analyze(row,grid=12){
 const n=row.n, c=row.occupancyNumerators.map(BigInt),P=BigInt(row.naturalPermanent),r=derangement(n);
 const v=c.map(x=>Number(x)/Number(P));
 const u=v.map((_,i)=>2*(n-i-1)/(n-1)),logs=Array.from({length:n},(_,j)=>Math.log(Math.max(1,j)));
 const bn=-v.reduce((sum,x,i)=>sum+x*logs[i+1],0),bu=logInt(r)-logInt(P);
 const planes=Array.from({length:grid+1},(_,k)=>{
   const t=k/grid,b=t*bn+(1-t)*bu,s=v.map((x,i)=>t*x+(1-t)*u[i]);
   return {k,b,s,order:s.map((_,i)=>i).sort((a,b)=>s[b]-s[a]||a-b)};
 });
 function lower(plane,pos){let L=plane.b,w=pos.size+1;
   for(const [i,j]of pos)L+=plane.s[i]*logs[j];
   for(const i of plane.order)if(!pos.has(i))L+=plane.s[i]*logs[w++];
   return L;
 }
 const byDepth=[],newCuts=[],T=1e-8;
 for(let depth=1;depth<=2;depth++){
   let a=0,b=0,alone=0,mixed=0,remaining=0;
   for(let i=0;i<n-1;i++)for(let j=depth===1?-1:0;j<(depth===1?0:n-1);j++){
     if(i===j)continue;const pos=new Map([[i,1]]);if(j!==-1)pos.set(j,2);
     let f=lower(planes[0],pos),g=lower(planes[grid],pos);
     if(f>T)a++;if(g>T)b++;if(Math.max(f,g)>T){alone++;continue;}
     let best=null,bound=-Infinity;for(let k=1;k<grid;k++){const x=lower(planes[k],pos);if(x>bound){best=k;bound=x;}}
     if(bound>T){mixed++;newCuts.push({distances:j<0?[i+1]:[i+1,j+1],naturalNumerator:best,denominator:grid,proposedLogLower:bound});}else remaining++;
   }
   byDepth.push({depth,flat:a,natural:b,union:alone,mixedExtra:mixed,remaining});
 }
 return {n,byDepth,newCuts};
}
module.exports={analyze,derangement};
if(require.main===module){const fs=require("node:fs");const rows=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));console.log(JSON.stringify(rows.map(r=>analyze(r)),null,2));}
