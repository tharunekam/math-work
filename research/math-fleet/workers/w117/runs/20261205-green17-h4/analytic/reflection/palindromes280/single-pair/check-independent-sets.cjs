'use strict';
function graphData(){const b=Array.from({length:278},(_,i)=>1n<<BigInt(i)),g=b.map(()=>0n);for(let d=1;16*d<278;d++)for(let a=0;a+16*d<278;a++){const points=Array.from({length:17},(_,j)=>a+j*d),rev=points.reduce((m,x)=>m|b[277-x],0n);for(const u of points)g[u]|=rev^b[277-u]}
 return g}
function hist(g){const n=278,b=Array.from({length:n},(_,i)=>1n<<BigInt(i)),vs=b.map((_,i)=>i).filter(i=>!(g[i]&b[i]));const independent=(i,j)=>vs[i]+vs[j]!==277&&!(g[vs[i]]&b[vs[j]]);
 let h=[0,vs.length,0,0,0],children=vs.map((_,i)=>vs.map((v,j)=>j).filter(j=>j>i&&independent(i,j)));for(let i=0;i<vs.length;i++)for(const j of children[i]){h[2]++;let tail=children[j].filter(k=>independent(i,k));for(let a=0;a<tail.length;a++){h[3]++;for(let k=a+1;k<tail.length;k++)if(independent(tail[a],tail[k]))h[4]++}}
 return h}
function maxIndependent(vals,mode){
 const vs=Array.from({length:mode==='original'?276:278},(_,i)=>i).filter(i=>!(vals[i]&(1n<<BigInt(i)))),n=vs.length,b=vs.map((_,i)=>1n<<BigInt(i)),ix=new Map(b.map((v,i)=>[v,i])),origIndex=new Map(vs.map((v,i)=>[v,i]));
 function endpair(x,y){let lo=Math.min(x,y),hi=Math.max(x,y);return 2*hi-lo===278}
 const adj=vs.map((u,i)=>vs.reduce((s,v,j)=>i!==j&&u+v!==277&&!(vals[u]&(1n<<BigInt(v)))&&(mode!=='original'||!endpair(u,v))?s|b[j]:s,0n));
 const ban=vs.map((u,i)=>vs.map((v,j)=>{let lo=Math.min(u,v),hi=Math.max(u,v),coords=[2*lo-hi,2*hi-lo,...((u+v)%2?[]:[(u+v)/2])];return coords.reduce((m,x)=>origIndex.has(x)?m|b[origIndex.get(x)]:m,0n)}));
 function colorSort(P){let a=[],cs=[],color=0;while(P){color++;let q=P;while(q){const v=q&-q,k=ix.get(v);a.push(k);cs.push(color);P^=v;q=(q^v)&~adj[k]}}return[a,cs]}
 let best=[],calls=0;function visit(P,rs){calls++;let [stack,c]=colorSort(P);for(let h=stack.length-1;h>=0;h--){if(rs.length+c[h]<=best.length)return;const i=stack[h];let nx=P&adj[i];if(mode!=='arbitrary')for(const j of rs)nx&=~ban[i][j];const ns=[...rs,i];if(!nx){if(ns.length>best.length)best=ns}else visit(nx,ns);P^=b[i]}}
 visit((1n<<BigInt(n))-1n,[]);return {mode,maximum:best.length,witness:best.map(i=>vs[i]).sort((a,b)=>a-b),calls}
}
const g=graphData();const stats={independentCounts:hist(g).slice(1),maxima:['arbitrary','red3','original'].map(m=>maxIndependent(g,m))};console.log(JSON.stringify(stats,null,2));
