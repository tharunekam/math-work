#!/usr/bin/env node
'use strict';
const {models, steps} = require('./models-and-word.json');
function verify(rows,steps){
 const perm=(a,b)=>b.map(i=>a[i]), inv=x=>x.map((_,i)=>x.indexOf(i)), id=Array.from({length:13},(_,i)=>i), permutations=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
 const T=Array.from({length:13},(_,i)=>id.map(j=>i===j?i:-1));
 for (const l of rows) for(const i of l) for(const j of l) if(i!==j){if(T[i][j]!==-1)throw Error('repeat pair');T[i][j]=l.find(k=>i!==k&&j!==k)}
 if(rows.length!==26||T.some(row=>row.some(x=>x<0)))throw Error('invalid model');
 const stats={cycles:[0,0],orderedLines:0,exterior:0,fail:0};
 for(const l of rows)for(const p of permutations){
  const [a,b,c]=p.map(i=>l[i]), gen=[T[a],T[b],T[c]];
  let w=perm(gen[0],gen[1]);
  for(const s of steps){if(s.conjugator.length){let h=id;for(const k of s.conjugator)h=perm(gen[k],h);w=perm(w,perm(h,perm(w,inv(h))))}const v=w;w=id;for(let j=0;j<s.exponent;j++)w=perm(v,w)}
  stats.orderedLines++;
  const orient=String([w[a],w[b],w[c]]);
  if(orient===String([b,c,a]))stats.cycles[0]++;else if(orient===String([c,a,b]))stats.cycles[1]++;else stats.fail++;
  for (const x of id) if(!l.includes(x)){stats.exterior++;if(w[x]!==x)stats.fail++}
 }
 return stats
}

function cubic(T,L){const outside=Array.from({length:13},(_,i)=>i).filter(x=>!L.includes(x)),g=L.map(p=>outside.map(x=>outside.indexOf(T[p][x])));const perms=[[0,1,2],[1,2,0],[2,0,1],[0,2,1],[1,0,2],[2,1,0]];let best=null;for(let x=0;x<10;x++)for(const order of perms){const list=[x],labels=new Map([[x,0]]),rows=[];for(let i=0;i<list.length;i++){const row=[];for(let c of order){const y=g[c][list[i]];if(!labels.has(y)){labels.set(y,list.length);list.push(y)}row.push(labels.get(y))}rows.push(row)}if(list.length<10)throw Error('disconnected');const k=rows.map(a=>a.join('')).join('');if(best===null||k<best)best=k}return{best,g,outside}}
function ord(gen){const n=gen[0].length,one=Array.from({length:n},(_,i)=>i),compose=(a,b)=>b.map(i=>a[i]),inv=p=>{const q=[];for(let i=0;i<n;i++)q[p[i]]=i;return q};let result=1,chain=[];for(let x=0;x<n;x++){const points=[x],rep=new Map([[x,one]]);for(let i=0;i<points.length;i++)for(const g of gen){const y=g[points[i]];if(!rep.has(y)){rep.set(y,compose(g,rep.get(points[i])));points.push(y)}}const next=new Map();for(let a of points)for(let g of gen){const h=compose(inv(rep.get(g[a])),compose(g,rep.get(a)));if(h.some((y,i)=>y!==i))next.set(h.join(','),h)}result*=points.length;chain.push(points.length);gen=[...next.values()]}return{result,chain}}

function pasches(rows) {
  let count=0;
  for(let a=0;a<rows.length;a++)for(let b=0;b<a;b++)
    for(let c=0;c<b;c++)for(let d=0;d<c;d++) {
      const occ=new Map();
      for(const j of [a,b,c,d])for(const x of rows[j])occ.set(x,(occ.get(x)||0)+1);
      if(occ.size===6&&[...occ.values()].every(v=>v===2))count++;
    }
  return count;
}
const summary=[];
for(const rows of models){
  const t=Array.from({length:13},(_,a)=>Array.from({length:13},(_,b)=>a===b?a:-1));
  for(const r of rows)for(const a of r)for(const b of r)if(a!==b)t[a][b]=r.find(x=>x!==a&&x!==b);
  const counts={};
  for(const r of rows){const g=cubic(t,r);if(!counts[g.best])counts[g.best]={lines:0,order:ord(g.g).result};counts[g.best].lines++;}
  const s=verify(rows,steps);
  if(s.cycles[0]!==156||s.cycles[1]||s.fail||s.exterior!==1560)throw Error('target failed');
  summary.push({pasches:pasches(rows),...s,connectedCubicGraphs:counts});
}
if(summary[0].pasches===summary[1].pasches)throw Error('need inequivalent systems');
console.log(JSON.stringify(summary,null,2));
