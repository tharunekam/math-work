import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {source,domains,geometry,denseQuads,denseReduce} from './generate-eight-strengthened.mjs';

function strictGraph(X,Q,z,D,G,denseQuads){let K=[...new Set([...X,...Q.flatMap(p=>p.q)])],core=[...X.slice(0,5),...K.filter(v=>!X.includes(v))],oldPos=new Set([...K,z]),basePairs=new Map();
 for(let i=0;i<core.length;i++)for(let j=0;j<i;j++)for(let o of G.sec(core[i],core[j])){let v=basePairs.get(o)||[];v.push([core[i],core[j]]);basePairs.set(o,v);}
 const all0=[...Q];for(let q of denseQuads(core,G))if(!all0.some(p=>q.every(v=>p.q.includes(v))))all0.push(G.plane(q));
 function failures(qs,vs){let joined=new Set(),occupied=new Set(),allset=new Set([...K,z,...vs]),rad=new Set([...K,...vs].flatMap(v=>G.sec(z,v)));
 for(let p of qs){for(let k=0;k<p.q.length;k++)for(let j=0;j<k;j++){const a=p.q[k],b=p.q[j],key=Math.min(a,b)*2187+Math.max(a,b);if(joined.has(key))return null;joined.add(key);}
  for(let o of p.ord){if(occupied.has(o)||allset.has(o)||rad.has(o))return null;occupied.add(o);}}
 let bad=[];const W=[...core,...vs];for(let j=0;j<W.length;j++)for(let k=0;k<j;k++){let a=W[j],b=W[k];if(!joined.has(Math.min(a,b)*2187+Math.max(a,b))&&G.sec(a,b).some(o=>occupied.has(o)||rad.has(o)))bad.push([a,b]);}
 return bad;}
 const prior=failures(all0,[]);if(prior===null)throw Error('invalid point');const marks=[],at=[];
 for(let y of D){let nf=[];for(let q of denseQuads([...core,y],G))if(q.includes(y))nf.push(G.plane(q));let b=failures([...all0,...nf],[y]);if(b&&b.length<=2&&!b.some(e=>e.includes(y))){marks.push(y);at.push(nf);}}
 const adj=marks.map(()=>new Uint8Array(marks.length));let edges=0;
 for(let i=0;i<marks.length;i++)for(let j=0;j<i;j++){let y=marks[i],v=marks[j],ls=G.sec(y,v);if(ls.some(o=>oldPos.has(o)))continue;
 let extra=[],merged=[...all0,...at[i],...at[j]];for(let o of ls)for(let [a,b]of basePairs.get(o)||[]){let q=[y,v,a,b];if(!extra.some(p=>q.every(k=>p.q.includes(k))))extra.push(G.plane(q));}
 let b=failures([...merged,...extra],[y,v]);if(b&&b.length<=2&&!b.some(e=>e.includes(y)||e.includes(v))){adj[i][j]=adj[j][i]=1;edges++;}}
 return {rays:marks,edges,adj,prior:prior.length};}

function cliqueAtLeast(graph,target,limit=20000000){let A=graph.adj,n=A.length,nodes=0,limitHit=false,found=null,best=[];
 let vertices=Array.from({length:n},(_,i)=>i);vertices.sort((a,b)=>A[b].reduce((p,q)=>p+q,0)-A[a].reduce((p,q)=>p+q,0));
 function go(V,path){if(++nodes>limit){limitHit=true;return;}if(path.length>best.length)best=[...path];if(path.length>=target){found=path;return;}
 let left=V,order=[],bounds=[],colour=0;while(left.length){colour++;let next=[],selected=[];for(let v of left){if(selected.some(u=>A[u][v]))next.push(v);else{selected.push(v);order.push(v);bounds.push(colour);}}left=next;}
 for(let i=order.length-1;i>=0;i--){if(path.length+bounds[i]<target)return;
 let v=order[i],next=order.slice(0,i).filter(w=>A[v][w]);go(next,[...path,v]);if(found||limitHit)return;}}
 go(vertices,[]);return {nodes,limitHit,witness:found&&found.map(i=>graph.rays[i]),largestVisited:best.length};}

export {strictGraph,cliqueAtLeast};
if(process.argv[1]&&path.resolve(process.argv[1])===fileURLToPath(import.meta.url)){
 const input=process.argv.slice(2).map(Number);if(!input.length||input.some(i=>!Number.isInteger(i)||i<0||i>=domains.length))throw Error('give one or more original pivot indices');
 const G=geometry(7);for(const index of input){const {X,Q,z,D}=source(index),planes=Q.map(q=>G.plane(q)),pool=denseReduce(X,planes,z,D,G).pool;
  const g=strictGraph(X,planes,z,pool,G,denseQuads),target=39-domains[index][4]-2+g.prior;
  const proof=cliqueAtLeast(g,target);console.log(JSON.stringify({index,board:domains[index][0],pivot:z,pool:pool.length,vertices:g.rays.length,edges:g.edges,prior:g.prior,target,...proof}));}
}
