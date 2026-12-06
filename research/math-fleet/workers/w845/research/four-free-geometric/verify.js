'use strict';
const {enumerate}=require('./enumerate');
const certificate=require('./four-free-results.json');
let visited=0,maximum=0;
for(const expected of certificate.results){
  const r=enumerate(expected.free,certificate.horizon);
  if(r.capped||r.best!==expected.best||r.visits!==expected.visits||
      JSON.stringify(r.counts.slice(9,r.best+2))!==JSON.stringify(expected.counts_from_degree_9)||
      JSON.stringify(r.witness)!==JSON.stringify(expected.witness))throw Error('mismatched search for '+r.free);
  let a=Array(r.best+1).fill(0n);a[0]=1n;
  for(let w=1;w<=9;w++){
    const prev=a;a=prev.slice();const row=r.witness[w-1];
    for(let j=1;j<=row.length;j++)for(let k=w*j;k<a.length;k++)
      a[k]+=(row[j-1]==='+'?1n:-1n)*prev[k-w*j];
  }
  if(a.some(t=>t< -1n||t>1n))throw Error('invalid raw witness');
  visited+=r.visits;maximum=Math.max(maximum,r.best);
}
if(visited!==certificate.summary.fullSearchNodes||maximum!==certificate.summary.best)throw Error('summary');
console.log(JSON.stringify({cases:certificate.results.length,visited,maximum}));
