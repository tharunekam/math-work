'use strict';
const fs = require('node:fs');
const path = require('node:path');
const {structural} = require('./verify-five-structure.cjs');
const {spectrumProof} = require('./verify-five-spectrum.cjs');
function verify(shard=0, count=1) {
  const tuples=structural(1,1).spectra.filter(v=>v[2]<=6&&v[3]<=9);
  const rows=fs.readFileSync(path.join(__dirname,'five-smallest-one.csv'),'utf8').trimEnd().split('\n').slice(1);
  if(tuples.length!==813||rows.length!==tuples.length)throw Error('candidate count');
  let closed=0,remaining=0,phases=0,systems=0,maxBits=0,maxFrontier=0;
  for(let i=shard;i<rows.length;i+=count){
    const v=tuples[i],cells=rows[i].split(',');
    if(cells.slice(0,5).join(',')!==v.join(','))throw Error('spectrum order');
    if(cells[5]==='remaining'){remaining++;continue;}
    if(cells[5]!=='closed')throw Error('status');
    const z=spectrumProof(v);
    const nodes=z.runs.map(q=>q.ledger.reduce((n,r)=>n+r[1],0));
    const expected=[...v,'closed',z.phases,z.systems,z.maxPrecision,z.maxFrontier,
      nodes.reduce((n,x,j)=>n+(j+1)*x,0),z.runs.reduce((n,q,j)=>n+(j+1)*q.ledger.length,0)].join(',');
    if(rows[i]!==expected)throw Error('certificate differs for '+v);
    closed++;phases+=z.phases;systems+=z.systems;maxBits=Math.max(maxBits,z.maxPrecision);maxFrontier=Math.max(maxFrontier,z.maxFrontier);
  }
  return {spectra:closed+remaining,closed,remaining,phases,systems,maxBits,maxFrontier};
}
if(require.main===module){
  const i=Number(process.argv[2]||0),n=Number(process.argv[3]||1);
  if(!Number.isSafeInteger(i)||!Number.isSafeInteger(n)||n<1||i<0||i>=n)throw Error('shard index and count required');
  console.log(JSON.stringify(verify(i,n),null,2));
}
module.exports={verify};
