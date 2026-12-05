#!/usr/bin/env node
'use strict';
const fs=require('node:fs');
const path=require('node:path');
const makeBCP=function makeBCP(rs){const neighbor=Array.from({length:557},()=>[]),size=Int16Array.from(rs,r=>r.length),singles=[];rs.forEach((r,i)=>{if(r.length===1)singles.push(i);for(const l of r)neighbor[278+l].push(i)});return g=>{const st=new Int8Array(279),counts=size.slice(),queue=[],trail=[],hints=[];let contradiction=false;function put(l,id){const v=Math.abs(l),s=Math.sign(l);if(st[v]===s)return;if(st[v]===-s){contradiction=true;if(id)hints.push(id);return}st[v]=s;queue.push(l);if(id){hints.push(id);trail.push(l)}}for(const l of g)put(l,0);for(const i of singles)if(!contradiction)put(rs[i][0],i+1);for(let k=0;k<queue.length&&!contradiction;k++){for(const i of neighbor[278-queue[k]]){if(--counts[i]>1)continue;let open=0,sat=false;for(const v of rs[i]){const b=st[Math.abs(v)]*Math.sign(v);if(b===1){sat=true;break}if(!b)open=v}if(sat)continue;if(!open){hints.push(i+1);contradiction=true;break}put(open,i+1);if(contradiction)break}}return{st,contradiction,trail,hints}}};
const pure=n=>{const r=[];for(let d=1;2*d<n;d++)for(let a=1;a+2*d<=n;a++)r.push([-a,-a-d,-a-2*d]);for(let d=1;16*d<n;d++)for(let a=1;a+16*d<=n;a++)r.push(Array.from({length:17},(_,j)=>a+d*j));return r};
const directCovers=function directCovers(n,original){
 const pts=original.slice().sort((a,b)=>a-b),all=Array.from({length:n+1},()=>[]),masks=pts.map((_,i)=>1n<<BigInt(i));
 for(let i=0;i<pts.length;i++)for(let j=i+1;j<pts.length;j++){const a=pts[i],b=pts[j],d=b-a;for(const v of [a-d,b+d,...(d%2===0?[a+d/2]:[])])if(v>=1&&v<=n)all[v].push({pair:[a,b],mask:masks[i]|masks[j]})}
 const edges=[];for(let d=1;16*d<n;d++)for(let a=1;a+16*d<=n;a++){const e=Array.from({length:17},(_,j)=>a+j*d);if(e.every(v=>all[v].length))edges.push({a,d,candidates:e.map(v=>all[v])})}
 const pop=m=>{let k=0;while(m){m&=m-1n;k++}return k};const rr=[];
 for(const edge of edges){
   let best=(1n<<BigInt(pts.length))-1n,count=pts.length,visited=0,leaf=0;const seen=new Set();
   function walk(mask,sz){visited++;if(sz>=count||seen.has(mask))return;seen.add(mask);let cand=null;
     for(const opts of edge.candidates){
       if(opts.some(o=>(o.mask&mask)===o.mask))continue;
       let usable=[];for(const o of opts){const add=o.mask&~mask,bits=pop(add);if(sz+bits<count)usable.push({m:mask|o.mask,extra:bits});}
       if(!usable.length)return;
       if(!cand||usable.length<cand.length)cand=usable;
     }
     if(!cand){best=mask;count=sz;leaf++;return}
     cand.sort((x,y)=>x.extra-y.extra);for(const o of cand)walk(o.m,sz+o.extra);
   }walk(0n,0);
   const support=pts.filter((_,i)=>Boolean(best&masks[i])), rows=edge.candidates.map((options,i)=>({index:i,cell:edge.a+edge.d*i,pair:options.find(o=>(o.mask&best)===o.mask).pair}));
   rr.push({a:edge.a,d:edge.d,support,cardinality:count,nodes_evaluated:visited,states:seen.size,incumbent_improvements:leaf,target_pairs:rows});
 }return rr
};
const data=JSON.parse(fs.readFileSync(path.join(__dirname,'sharp-extension.json')));
const core=data.one_based_original_reds;
function check(v,why){if(!v)throw Error(why)}
for(const [l,r,bad] of data.bare_numeric_boundary_grid){
  const n=256+l+r,rows=pure(n),q=makeBCP(rows)(core.map(x=>l+x));
  check(q.contradiction===bad&&bad===(l>=3||r>=2),'incorrect boundary '+l+','+r);
}
for(const point of data.direct_ternary_cover_certificates){
  const opts=directCovers(256+point.l+point.r,core.map(x=>x+point.l));
  check(JSON.stringify(opts)===JSON.stringify(point.results),'incorrect pair cover');
  for(const p of opts)for(const row of p.target_pairs){
    const [a,b]=row.pair,y=row.cell;
    check(p.support.includes(a)&&p.support.includes(b)&&a<b&&(y+b===2*a||a+y===2*b||a+b===2*y),'invalid forbidden progression');
  }
}
for(const [n,red]of [[256,core],[256,core.concat(15)],[259,data.maximal_one_based_reds]]){
  const bits=new Set(red);check(pure(n).every(row=>row.some(x=>x<0?!bits.has(-x):bits.has(x))),'bad coloring');
}
const single=makeBCP(pure(256))(core);
check(!single.contradiction && Array.from({length:256},(_,i)=>i+1).filter(i=>!single.st[i]).join(',')==='15','single remaining optional site');
const max=makeBCP(pure(259))(core.map(x=>x+2));
check(!max.contradiction&&Array.from({length:259},(_,i)=>i+1).every(i=>max.st[i]!==0),'259-cell uniqueness');
const exact=Array.from({length:259},(_,i)=>i+1).filter(i=>max.st[i]===1);
check(JSON.stringify(exact)===JSON.stringify(data.maximal_one_based_reds),'different extremal coloring');
console.log('Checked four directly blocked APs, 242 oriented exclusions, all 276 boundary positions, and the unique 259-cell extension.');
