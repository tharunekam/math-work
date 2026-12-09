'use strict';
function subsets(input){
const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a};
const K=(a,b=0n,d=1n)=>{a=BigInt(a);b=BigInt(b);d=BigInt(d);if(!d)throw Error("zero denominator");const g=gcd(gcd(a,b),d)*(d<0n?-1n:1n);return [a/g,b/g,d/g]};
const key=a=>a.join(","),parse=s=>s.split(",").map(BigInt),zero=K(0);
const add=(a,b)=>K(a[0]*b[2]+b[0]*a[2],a[1]*b[2]+b[1]*a[2],a[2]*b[2]);
const sub=(a,b)=>add(a,[-b[0],-b[1],b[2]]);
const mul=(a,b)=>K(a[0]*b[0]+5n*a[1]*b[1],a[0]*b[1]+a[1]*b[0],a[2]*b[2]);
const scale=(a,k)=>K(a[0]*BigInt(k),a[1]*BigInt(k),a[2]),sq=a=>mul(a,a);
const div=(a,b)=>mul(a,K(b[0]*b[2],-b[1]*b[2],b[0]*b[0]-5n*b[1]*b[1]));
const digs=x=>Array.from({length:4},(_,i)=>Math.floor(x/3**i)%3),enc=a=>a.reduce((s,x,i)=>s+((x%3+3)%3)*3**i,0);
const fm=(a,b)=>{let c=Array(7).fill(0);digs(a).forEach((x,i)=>digs(b).forEach((y,j)=>c[i+j]+=x*y));for(let k=6;k>=4;k--){c[k-4]+=c[k];c[k-3]+=2*c[k]}return enc(c.slice(0,4))};
const norm=a=>{let r=1;for(let i=0;i<10;i++)r=fm(r,a);return r},diff=(a,b)=>enc(digs(a).map((x,i)=>x-digs(b)[i]));
const cases=[["A",[0,1,3,5,10,23,27,29,34,43,57],[[1,0],[-1,3],[1,2],[-1,5],[0,1],[1,1],[-1,4]]],["B",[0,1,3,11,14,35,39,43,56,65,71],[[1,0],[8,-3],[4,-1],[11,-4],[15,-5],[1,1],[29,-11]]]];
const results=[];
for(const [name,pts,vs] of cases){
 const data=input.results.find(x=>x.name===name);if(data.nonfield.length)throw Error("nonfield candidates not included");
 const P=vs.map(([a,b])=>K(2*a+3*b,b)),pal=new Map([1,2,43,44,75,76,77].map((l,i)=>[l,P[i]])),old=new Set(P.map(key)),n=11;
 const d=pts.map(a=>pts.map(b=>a===b?zero:pal.get(norm(diff(a,b)))));
 const gram=(i,j)=>sub(add(d[0][i],d[0][j]),d[i][j]),G=gram(1,1),H=gram(1,2),J=gram(2,2),D=sub(mul(G,J),sq(H)),den=scale(D,2);
 const V=pts.map((_,i)=>[gram(1,i),gram(2,i)]),C=data.candidates.map(c=>c.p.map(parse));
 const dist=(a,b)=>{const x=sub(a[0],b[0]),y=sub(a[1],b[1]);return key(div(add(sub(mul(J,sq(x)),scale(mul(H,mul(x,y)),2)),mul(G,sq(y))),den))};
 const base=new Map();for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const q=dist(V[i],V[j]);base.set(q,(base.get(q)||0)+1)}
 const spokes=C.map((c,i)=>{const list=V.map(v=>dist(c,v));if(list.includes(key(zero)))throw Error("duplicate base point");const fresh=[...new Set(list.filter(q=>!old.has(q)))].sort();if(fresh.join("|")!==data.candidates[i].fresh.join("|"))throw Error("spoke mismatch");return list});
 const links=C.map((c,i)=>C.map((e,j)=>i===j?null:dist(c,e)));
 const stats=[];
 for(const budget of [1,2,3,4,5]){
  let sizes={},best=[],minRare=Infinity,minRareExample=null,maximalHist=[];
  const merge=(l,extra)=>{const t=new Set(l);for(const q of extra)if(!old.has(q))t.add(q);return t};
  function rec(chosen,available,labels,hist){
   const size=n+chosen.length,rare=[...hist.values()].filter(x=>x<=size).length;
   sizes[chosen.length]=(sizes[chosen.length]||0)+1;
   if(rare<minRare){minRare=rare;minRareExample={chosen:chosen.slice(),hist:[...hist.values()].sort((a,b)=>a-b)}}
   if(!best.length||chosen.length>best[0].length){best=[chosen.slice()];maximalHist=[[...hist.values()].sort((a,b)=>a-b)]}else if(chosen.length===best[0].length){best.push(chosen.slice());maximalHist.push([...hist.values()].sort((a,b)=>a-b))}
   for(let ix=0;ix<available.length;ix++){const j=available[ix],added=spokes[j].concat(chosen.map(i=>links[i][j])),next=merge(labels,added);if(next.size>budget)continue;
    const h=new Map(hist);for(const q of added)h.set(q,(h.get(q)||0)+1);
    const future=available.slice(ix+1).filter(k=>merge(next,spokes[k].concat(chosen.map(i=>links[i][k]),[links[j][k]])).size<=budget);
    rec(chosen.concat(j),future,next,h);
   }
  }
  rec([],C.map((_,i)=>i).filter(i=>data.candidates[i].fresh.length<=budget),new Set(),base);
  stats.push({budget,maximumSites:n+best[0].length,sizes,maximal:best,maximalHist,minRare,minRareExample});
 }
 results.push({name,stats});
}
return results;
}
const fs=require('node:fs'); console.log(JSON.stringify(subsets(JSON.parse(fs.readFileSync(process.argv[2],'utf8')))));
