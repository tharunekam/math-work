'use strict';
const assert=require('node:assert/strict');
const {points,tableKey,flips,flipPerm}=require('./pentahedron-triangle-equality.cjs');
const {forcedHull,addLines}=require('./pentahedron-equality-geometry.cjs');

function checkThreeCompanionTraces(ref,witnesses){
  const planes=ref.planes.map((H,i)=>i<8?H:[]), keep=new Set(planes.flat());
  const lines=ref.lines.filter(l=>l.every(v=>keep.has(v)));
  const op=ref.op.map((row,i)=>Int16Array.from(row,(v,j)=>keep.has(i)&&keep.has(j)&&keep.has(v)?v:-1));
  const sub={...ref,planes,lines,op};
  assert.equal(keep.size,57);
  assert.equal(lines.length,36);
  for(const [seed,conditions] of witnesses){
    assert.ok([...points(seed),...conditions.flatMap(points)].every(v=>keep.has(v)));
    assert.equal(forcedHull(addLines(sub,conditions),points(seed)).reason,'foreign');
  }
}


function universal(catalogue){
 const {geometry:z,all,lookup,allowed}=catalogue;
 const reflection=flips(z,[0,1,2]);
 function coord(h){
   const O=z.H[h],L=O.slice(1,4),X=O.slice(7);
   const pairs=L.map(c=>{const r=[];for(const x of X)for(const y of X)if(x<y&&z.op[x][y]===c)r.push(x,y);if(r.length!==2)throw Error('fiber');return r;});
   return [...L,O[0],...O.slice(4,7),...pairs.flat()];
 }
 function label(e,inv){
   return e.map(w=>points(w).map(x=>inv.get(x)).sort((a,b)=>a-b).join('.')).sort().join(',');
 }
 const c0=coord(0),u0=new Map(c0.map((x,i)=>[x,i])),U=new Map(all[0].map((q,j)=>[label(q.lines,u0),j]));
 const localIndex=all.slice(0,3).map((r,h)=>{const x=new Map(coord(h).map((p,i)=>[p,i]));return r.map(q=>U.get(label(q.lines,x)));});
 const expanded=new Set();
 for(let bit=0;bit<64;bit++){
  const p=flipPerm(reflection,bit),maps=[0,1,2].map(h=>all[h].map(q=>lookup[h].get(tableKey(q,p))));
  for(const [a,b,c]of allowed)expanded.add(640*(640*localIndex[0][maps[0][a]]+localIndex[1][maps[1][b]])+localIndex[2][maps[2][c]]);
 }
 const piMaps={};for(const p of [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]){
  const old=[...p,3,...p.map(x=>x+4),...p.flatMap(x=>[7+2*x,8+2*x])];
  const m=new Map(c0.map((x,i)=>[x,old[i]]));
  const f=all[0].map(q=>U.get(label(q.lines,m)));if(f.includes(undefined))throw Error('sym');piMaps[p.join('')]=f;
 }
 const triples=[...expanded].map(x=>[Math.floor(x/409600),Math.floor(x/640)%640,x%640]);
 const bodies=all[0].map(q=>q.lines.map(w=>points(w).map(v=>u0.get(v))));
 return {triples,piMaps,bodies};
}

function tight(z) {
 const N=[],pairsBy=[];for(let t=0;t<10;t++){
   const H=z.H[t],T=H.slice(1,4),X=H.slice(7),rb=T.map(c=>{const r=[];
     for(const u of X)for(const v of X)if(u<v&&z.op[u][v]===c)r.push([u,v]);return r;});
   const good=rb.every(r=>r.length===1)&&new Set(rb.flat(2)).size===6;
   N.push(good);pairsBy.push(good?Object.fromEntries(T.map((c,i)=>[c,rb[i][0]])):{});
 }
 const origin=[0,1,2,3,4],E=[];for(const i of origin)for(const j of origin)if(i<j)E.push([i,j]);
 const ts=[];for(const v of origin){const hs=E.flatMap((e,i)=>e.includes(v)?[i]:[]);
 for(const omit of hs){const h=hs.filter(i=>i!==omit);if(h.every(i=>N[i])&&h.every((i,k)=>h.slice(0,k).every(j=>z.H[i].filter(p=>z.H[j].includes(p)).length===3)))ts.push([v,...h]);}}
 return {normal:N.flatMap((x,i)=>x?[i]:[]),tri:ts};
}

function verifyEmbedding(ref,z,hs,pp) {
  // pp sends actual original-plane indices to the reference labels 0,1,2,3,4.
  const inv=[];pp.forEach((v,i)=>inv[v]=i);
  const map=[];
  const edge=(a,b)=>ref.E.findIndex(e=>e.includes(a)&&e.includes(b));
  const put=(i,v)=>{assert.ok(Number.isInteger(v)&&v>=0);if(map[i]!==undefined)assert.equal(map[i],v);map[i]=v;};
  for(const [t,[a,b]] of ref.E.entries())put(t,edge(inv[a],inv[b]));
  for(let t=0;t<10;t++)for(let u=t+1;u<10;u++)if(ref.disjoint(t,u))put(ref.prod(t,u),z.op[map[t]][map[u]]);
  for(let k=0;k<5;k++)for(let j=0;j<4;j++)put(25+4*k+j,25+4*inv[k]+j);
  function pair(G,h,l){
    const xs=G.H[h].slice(7),pairs=[];
    for(const x of xs)for(const y of xs)if(x<y&&G.op[x][y]===l)pairs.push([x,y]);
    assert.equal(pairs.length,1);
    return pairs[0];
  }
  for(let h=0;h<3;h++){
    assert.equal(map[h],hs[h]);
    for(const c of ref.H[h].slice(1,4)){
      const A=pair(ref,h,c),B=pair(z,hs[h],map[c]);
      put(A[0],B[0]);put(A[1],B[1]);
    }
  }
  const rp=[...ref.P,...ref.H.slice(0,3)],ap=[...inv.map(i=>z.P[i]),...hs.map(h=>z.H[h])];
  const keep=new Set(rp.flat());assert.equal(keep.size,57);
  assert.equal(new Set([...keep].map(i=>map[i])).size,57);
  for(let i=0;i<rp.length;i++)assert.deepEqual(new Set(rp[i].map(v=>map[v])),new Set(ap[i]));
  const lines=ref.lines.filter(l=>l.every(v=>keep.has(v)));
  assert.equal(lines.length,36);
  for(const [a,b,c] of lines)assert.equal(z.op[map[a]][map[b]],map[c]);
}


function tightRelations(z,U,ref){
 const local=tight(z).tri, vars=[0,1,2,3,4],E=[];
 for(const i of vars)for(const j of vars)if(i<j)E.push([i,j]);
 const inverse={};for(const [s,p]of Object.entries(U.piMaps)){const y=[];p.forEach((v,j)=>y[v]=j);inverse[s]=y;}
 const rel=[];
 for(const [v,...hs] of local){const os=hs.map(h=>E[h].find(u=>u!==v)),rest=vars.find(u=>u!==v&&!os.includes(u));
  const pp=[];pp[v]=0;[...os,rest].forEach((u,i)=>pp[u]=i+1);
  verifyEmbedding(ref,z,hs,pp);
  const image=E.map(([a,b])=>E.findIndex(e=>e.includes(pp[a])&&e.includes(pp[b])));
  const maps=hs.map(h=>{const target=z.H[h].slice(1,4).map(w=>image[w]),r=[...target].sort((a,b)=>a-b);
   return inverse[target.map(x=>r.indexOf(x)).join('')];});
  rel.push({vars:hs,rows:U.triples.map(q=>q.map((x,i)=>maps[i][x]))});
 }return rel;
}
function reduceRelations(rel){
 let any=true;
 while(any){any=false;for(let i=0;i<rel.length;i++)for(let j=0;j<rel.length;j++)if(i!==j){
  const a=rel[i],b=rel[j],shared=a.vars.filter(h=>b.vars.includes(h));if(!shared.length)continue;
  const ix=shared.map(v=>a.vars.indexOf(v)),jx=shared.map(v=>b.vars.indexOf(v));
  const code=(row,pos)=>pos.length===1?row[pos[0]]:row[pos[0]]*640+row[pos[1]];
  const allowed=new Set(b.rows.map(q=>code(q,jx)));
  const remain=a.rows.filter(q=>allowed.has(code(q,ix)));
  if(!remain.length)return false;if(remain.length!==a.rows.length){a.rows=remain;any=true;}
 }}
 return true;
}


function coordinateTables(z,h,U){
 const X=z.H[h].slice(7),L=z.H[h].slice(1,4),p=L.map(c=>{const r=[];for(const x of X)for(const y of X)if(x<y&&z.op[x][y]===c)r.push(x,y);return r;});
 if(p.some(r=>r.length!==2))throw Error('not normal');
 const labels=[...L,z.H[h][0],...z.H[h].slice(4,7),...p.flat()];
 return U.map(t=>({triples:t.map(q=>q.map(x=>labels[x]))}));
}
function joinAB(a,b){
 const shared=a.vars.filter(v=>b.vars.includes(v)),aix=shared.map(v=>a.vars.indexOf(v)),bix=shared.map(v=>b.vars.indexOf(v));
 const extras=b.vars.map((v,i)=>shared.includes(v)?-1:i).filter(i=>i>=0),groups=new Map();
 const key=(q,k)=>k.reduce((r,i)=>640*r+q[i],0);
 for(const v of b.rows){const k=key(v,bix);if(!groups.has(k))groups.set(k,[]);groups.get(k).push(v);}
 const out=[];for(const v of a.rows)for(const w of groups.get(key(v,aix))||[])out.push([...v,...extras.map(i=>w[i])]);
 return {vars:[...a.vars,...extras.map(i=>b.vars[i])],rows:out};
}

module.exports={checkThreeCompanionTraces,universal,tightRelations,reduceRelations,coordinateTables,joinAB};
