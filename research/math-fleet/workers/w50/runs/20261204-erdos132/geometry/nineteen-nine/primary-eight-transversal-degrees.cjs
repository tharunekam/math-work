'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {layout}=require('./primary-eight-one-outsider-edge.cjs');
const pop=x=>{let c=0;for(;x;x&=x-1)c++;return c;};
const bits=(m,n)=>Array.from({length:n},(_,j)=>j).filter(j=>m>>j&1);
function forestKey(A){const seen=new Set(),keys=[];let count=0;
 for(let i=0;i<A.length;i++)if(A[i]&&!seen.has(i)){let component=[],stack=[i],twice=0;seen.add(i);
  while(stack.length){const v=stack.pop();component.push(v);twice+=pop(A[v]);for(const j of bits(A[v],A.length))if(!seen.has(j)){seen.add(j);stack.push(j);}}
  if(twice!==2*(component.length-1))return null;count+=twice/2;
  function rooted(v,p){return '('+bits(A[v],A.length).filter(j=>j!==p).map(j=>rooted(j,v)).sort().join('')+')';}
  keys.push(component.map(v=>rooted(v,-1)).sort()[0]);
 }return {id:keys.sort().join('|'),count};}
function table(excluded=[197]){
 const data=Array.from({length:64},()=>new Map()),oldPairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
 const shapes=graphOrbits(10,8,10).map((e,i)=>({i,e})).filter(x=>!excluded.includes(x.i)&&!coverAtMost(x.e,4)&&coverAtMost(x.e,5));
 for(const {e,i} of shapes){let adj=Array(10).fill(0);for(const [a,b]of e){adj[a]|=1<<b;adj[b]|=1<<a;}
  for(let sites=0;sites<1024;sites++){const ids=bits(sites,10),r=ids.length;if(r>4)continue;
   const F=forestKey(adj.map((a,j)=>(sites>>j&1)?0:a&~sites));if(!F||!F.count)continue;
   for(let active=0;active<16;active++){const old=bits(active,4);if(old.length!==r)continue;
    for(const sign of [1,-1])for(let shift=0;shift<Math.max(r,1);shift++){
     const pos=Array(4).fill(-1);old.forEach((a,j)=>{pos[a]=ids[(r+shift+sign*j)%r];});
     const hs=oldPairs.reduce((v,[a,b],j)=>pos[a]>=0&&pos[b]>=0&&((adj[pos[a]]>>pos[b])&1)?v|1<<j:v,0);
     const w=pos.map(v=>v<0?0:pop(adj[v]&~sites)),code=w.reduce((s,x)=>s*8+x,0);
     let g=data[hs].get(F.id);if(!g){g={c:F.count,weights:new Map()};data[hs].set(F.id,g);}g.weights.set(code,w);
    }
   }
  }
 }return {data,oldPairs,shapes};}
function solve(i,db=table()){
 const edges=graphOrbits(8,9,11)[i],q=layout(8,edges),{data,oldPairs}=db,I=q.signed.map(t=>bits(t,8)),s0=q.signed.findIndex(t=>q.signed.includes(255^t)),s1=q.signed.indexOf(255^q.signed[s0]);
 if(s0<0||!q.gaps.length)return {i,rows:[],reason:'no crossing outsider edge'};
 const rows=[],stats={considered:0,matched:0};
 for(let H=0;H<(1<<q.H.length);H++){const selected=q.H.filter((_,j)=>H>>j&1),local=I.map(old=>oldPairs.reduce((s,[a,b],j)=>selected.includes((1<<old[a])|(1<<old[b]))?s|(1<<j):s,0));
  const sides=local.map(x=>data[x]);for(const [F,first] of sides[s0]){if(!sides.every(m=>m.has(F)))continue;const second=sides[s1].get(F),c=first.c;
   for(const l of first.weights.values())for(const r of second.weights.values()){const freq=pop(H)+c+l.reduce((a,b)=>a+b,0)+r.reduce((a,b)=>a+b,0);if(freq<20)continue;stats.considered++;
    const w=Array(8).fill(0);I[s0].forEach((a,j)=>w[a]=l[j]);I[s1].forEach((a,j)=>w[a]=r[j]);
    if(!I.every((old,j)=>sides[j].get(F).weights.has(old.reduce((v,k)=>8*v+w[k],0))))continue;
    stats.matched++;rows.push({H,c,F,freq,w});
   }
  }
 }return {i,stats,rows};}
module.exports={table,solve,forestKey,layout,pop,bits};
if(require.main===module){const z=solve(Number(process.argv[2]));console.log(JSON.stringify(z));}
