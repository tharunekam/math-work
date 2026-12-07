"use strict";
function demand(v,msg){if(!v)throw Error(msg);}
function triplesUnique(xs){
 const seen=new Set();
 for(let i=0;i<xs.length;i++)for(let j=i;j<xs.length;j++)for(let k=j;k<xs.length;k++){
   const s=xs[i]+xs[j]+xs[k];if(seen.has(s))return false;seen.add(s);
 }
 return true;
}
function ramsey(){
 const edges=[],index=new Map();
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){index.set(i*6+j,edges.length);edges.push([i,j]);}
 const triangles=[];
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++){
   triangles.push((1<<index.get(i*6+j))|(1<<index.get(i*6+k))|(1<<index.get(j*6+k)));
 }
 const hist={};
 for(let m=0;m<1<<edges.length;m++){
   let n=0;for(const t of triangles){const w=t&m;if(!w||w===t)n++;}
   demand(n>=1,"monochromatic triangle");hist[n]=(hist[n]||0)+1;
 }
 return {colourings:1<<edges.length,minimum:Math.min(...Object.keys(hist).map(Number)),histogram:hist};
}
function construction(){
 const query=Array.from({length:5},(_,i)=>8n**BigInt(i)),g=[[],[]],charts=[[],[]],M=8n*query[4];
 demand(triplesUnique(query),"true query");
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
   const c=j-i===1||j-i===4?0:1;
   const a=M*8n**BigInt(g[c].length);
   g[c].push([i,j]);charts[c].push(a,a+query[j]-query[i]);
 }
 const diffs=charts.map(x=>{
   demand(triplesUnique(x),"true chart");
   const d=new Set();for(const a of x)for(const b of x)if(a>b)d.add(a-b);
   return d;
 });
 const union=[...new Set(charts.flat())];
 for(let c=0;c<2;c++)for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
   const intended=g[c].some(([a,b])=>a===i&&b===j);
   demand(diffs[c].has(query[j]-query[i])===intended,"precise edge colour");
 }
 const maxCarriers=charts.map(x=>{
   let max=0;
   for(const u of x)for(const v of query)for(const sign of [1n,-1n]){
     const b=v-sign*u,Y=new Set(x.map(z=>sign*z+b));
     max=Math.max(max,query.filter(z=>Y.has(z)).length);
   }
   return max;
 });
 demand(maxCarriers.every(v=>v===2)&&!triplesUnique(union),"genuinely unrelated charts");
 return {query:query.map(String),sizes:charts.map(x=>x.length),maxCarriers,ordinaryUnionIsB3:triplesUnique(union)};
}
function lex(h){
 const n=5**h;
 function colour(a,b){
   for(let i=0;i<h;i++){
     const x=a%5,y=b%5;
     if(x!==y){const d=Math.abs(x-y);return 2*i+(d===1||d===4?0:1);}
     a=Math.floor(a/5);b=Math.floor(b/5);
   }
   throw Error("equal words");
 }
 let checked=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
   const c=colour(i,j);demand(colour(i,k)!==c||colour(j,k)!==c,"product triangle");checked++;
 }
 return {h,n,colours:2*h,checked};
}
function run(){return {ramsey:ramsey(),construction:construction(),lex:[1,2,3].map(lex)};}
console.log(JSON.stringify(run(),null,2));
