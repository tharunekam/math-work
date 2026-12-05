import {pathToFileURL} from 'node:url';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
export function bareFragmentBank(A,initial){
  const {plus,minus,rep,neg,axis}=A,N=2187,S=new Int16Array(N).fill(-1);
  for(const [d,t] of initial)S[d]=t;
  const shapes=new Map(),buf=new Int16Array(28),marks=new Int32Array(N);let inc=0,cases=0;
  function canonical(P){
    let best=null,bestList=null,bestOff=0;
    for(const p of P){const tr=P.map(x=>minus(x,p)).sort((a,b)=>a-b),key=tr.map(x=>String.fromCharCode(64+x)).join('');if(best===null||key<best){best=key;bestList=tr;bestOff=p;}}
    return [best,bestList,bestOff];
  }
  for(const [d] of initial)for(let y=1;y<N;y++)if(y!==d){
    inc++;cases++;buf[0]=0;buf[1]=d;buf[2]=y;marks[0]=marks[d]=marks[y]=inc;let n=3;
    for(let i=1;i<n&&n<28;i++)for(let j=0;j<i&&n<28;j++){
      const a=buf[i],b=buf[j],t=S[axis(a,b)];if(t<0)continue;const z=minus(t,plus(a,b));if(marks[z]!==inc){marks[z]=inc;buf[n++]=z;}
    }
    if(n>27)throw Error('baseline ambient obstruction');
    if(n<5)continue;const [key,pts,off]=canonical([...buf.subarray(0,n)]);
    if(!shapes.has(key))shapes.set(key,{points:pts,seed:[minus(0,off),minus(d,off),minus(y,off)]});
  }
  const rows=[...shapes.values()].sort((a,b)=>b.points.length-a.points.length||a.points.join().localeCompare(b.points.join()));
  return {normalized_seed_trials:cases,rows};
}
export function buildBareGlue(A,base,fragments){
 const {plus,minus,axis,rep,neg}=A,N=2187,D0=new Map(base),index=new Map(),fn=fragments.length;
 const findKey=(a,b)=>Math.min(a,b)*N+Math.max(a,b);
 function bareClose(seed){
  const out=seed.slice(),used=new Set(out);
  for(let i=1;i<out.length;i++)for(let j=0;j<i;j++){
    const a=out[i],b=out[j],t=D0.get(axis(a,b));if(t===undefined)continue;const x=minus(t,plus(a,b));if(!used.has(x)){used.add(x);out.push(x);}
  }return out;
 }
 for(let n=0;n<fn;n++){
  const pts=fragments[n].points;
  for(let i=2;i<pts.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
   const tri=[pts[k],pts[j],pts[i]],sum=plus(tri[0],plus(tri[1],tri[2]));
   if(![[0,1],[1,2],[0,2]].some(([a,b])=>D0.has(axis(tri[a],tri[b]))&&D0.get(axis(tri[a],tri[b]))!==sum)||bareClose(tri).length===pts.length)continue;
   for(let q=0;q<3;q++){
    const a=tri[q],b=tri[(q+1)%3],c=tri[(q+2)%3],key=findKey(minus(b,a),minus(c,a));
    if(!index.has(key))index.set(key,[]);index.get(key).push(n*N+a);
   }
  }
 }
 function closure(seed,D,cert=false){
  const pts=seed.slice(),seen=new Set(pts),steps=[],usedMatches=new Set();let lineCursor=1,tripleCursor=2;
  while(pts.length<28&&lineCursor<pts.length){
   for(;lineCursor<pts.length&&pts.length<28;lineCursor++)for(let j=0;j<lineCursor&&pts.length<28;j++){
    const x=pts[lineCursor],y=pts[j],d=axis(x,y),t=D.get(d);if(t===undefined)continue;
    const z=minus(t,plus(x,y));if(!seen.has(z)){seen.add(z);pts.push(z);if(cert)steps.push(['join',x,y,d,t,z]);}
   }
   for(;tripleCursor<pts.length&&pts.length<28;tripleCursor++)for(let j=1;j<tripleCursor&&pts.length<28;j++)for(let k=0;k<j&&pts.length<28;k++){
    const a=pts[k],b=pts[j],c=pts[tripleCursor],key=findKey(minus(b,a),minus(c,a));const L=index.get(key);if(!L)continue;
    for(const code of L){
     const ix=Math.floor(code/N),shift=minus(a,code%N),tag=ix*N+shift;if(usedMatches.has(tag))continue;usedMatches.add(tag);
     const add=[];for(const p of fragments[ix].points){const x=plus(p,shift);if(!seen.has(x)){seen.add(x);pts.push(x);add.push(x);if(pts.length===28)break;}}
     if(add.length&&cert)steps.push(['glue',ix,shift,[a,b,c],add]);if(pts.length===28)break;
    }
   }
  }
  return {seed,points:pts,steps};
 }
 const fixed=fragments.map(f=>closure(f.seed,D0).points);
 const normalized=fixed.map((pts,i)=>({seed:fragments[i].seed,points:pts}));
 const byUnknown=new Map();
 for(let i=0;i<normalized.length;i++){const {points}=normalized[i];for(let a=1;a<points.length;a++)for(let b=0;b<a;b++){
   const d=axis(points[a],points[b]);if(D0.has(d))continue;if(!byUnknown.has(d))byUnknown.set(d,[]);byUnknown.get(d).push([i,plus(points[a],points[b])]);
 }}
 const extraSeeds=new Set();
 function test(D,budget=1500){
  const newAxis=[...D].filter(([d])=>!D0.has(d)).map(([d])=>d),seenSeeds=new Set();let tried=0;
  function trySeed(seed){
   const [a,b,c]=seed,tag=seed.join();if(seenSeeds.has(tag))return null;seenSeeds.add(tag);if(++tried>budget)return null;
   const v=closure(seed,D);if(v.points.length!==28)return null;extraSeeds.add(tag);return closure(seed,D,true);
  }
  for(const sk of extraSeeds){const q=trySeed(sk.split(',').map(Number));if(q)return q;}
  for(const d of newAxis)for(const [i,sum] of byUnknown.get(d)||[]){
   if(normalized[i].points.includes(minus(D.get(d),sum)))continue;
   const q=trySeed(normalized[i].seed);if(q)return q;if(tried>=budget)return null;
  }
  const all=[...D.keys()].flatMap(x=>[x,neg[x]]).sort((a,b)=>a-b);
  for(const d of newAxis)for(const u of [d,neg[d]])for(const v of all){
   if(u===v||minus(D.get(d),u)===v)continue;const q=trySeed([0,u,v]);if(q)return q;if(tried>=budget)return null;
  }
  return null;
 }
 return {closure,test,shapes:index.size,normalized};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const e=literalSpecimen323(),r=bareFragmentBank(e.A,e.orig),g=buildBareGlue(e.A,e.orig,r.rows),raw={},grown={};for(const f of r.rows)raw[f.points.length]=(raw[f.points.length]||0)+1;for(const f of g.normalized)grown[f.points.length]=(grown[f.points.length]||0)+1;
 console.log(JSON.stringify({normalized_seed_trials:r.normalized_seed_trials,initial_fragments:r.rows.length,raw_sizes:raw,generating_shapes:g.shapes,first_glued_sizes:grown}));
}
