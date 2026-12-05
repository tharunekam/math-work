#!/usr/bin/env node
'use strict';
function findFive(allowed){const n=69,rows=[];for(let d=1;16*d<n;d++)for(let a=0;a+16*d<n;a++)rows.push(Array.from({length:17},(_,j)=>a+j*d).filter(x=>allowed.has(x)));if(rows.some(r=>!r.length))return null;const red=[],chosen=new Set;function can(x){if(chosen.has(x))return false;for(const y of red){if(chosen.has(2*x-y)||chosen.has(2*y-x)||((x+y)%2===0&&chosen.has((x+y)/2)))return false}return true}function search(){let best=null;for(const r of rows){if(r.some(x=>chosen.has(x)))continue;const live=r.filter(can);if(!live.length)return null;if(best===null||live.length<best.length)best=live}if(best===null){if(red.length>=5)return [...red].sort((a,b)=>a-b);best=[...allowed].filter(can)}for(const x of best){red.push(x);chosen.add(x);const found=search();if(found)return found;chosen.delete(x);red.pop()}return null}return search()}
const masks = [13,14,15,16].map(t => {
  const anchor=[t,t+17,t+22,t+39];
  const forced=new Set();
  for(const a of anchor)for(const b of anchor)if(b>a)for(const x of [2*a-b,2*b-a,(a+b)/2]){
    if(Number.isInteger(x)&&x>=0&&x<69)forced.add(x);
  }
  const extra=[...forced].sort((a,b)=>a-b),legal=[];
  for(let mask=0;mask<2**extra.length;mask++){
    const active=new Set(anchor.concat(extra.filter((_,j)=>mask&(1<<j))));
    if(!findFive(active))legal.push(mask);
  }
  const maximal=legal.filter(m=>!legal.some(q=>q!==m&&(q&m)===m));
  if(extra.length!==8||legal.length!==212||maximal.length!==11)throw Error('incorrect inclusion lattice');
  return {t,extra,maximal:maximal.map(m=>extra.filter((_,j)=>m&(1<<j)))};
});
console.log(JSON.stringify(masks,null,2));
