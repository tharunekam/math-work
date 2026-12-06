'use strict';
const fs = require('node:fs');
const path = require('node:path');
const {rectProof} = require('./verify-velocity-rectangles.cjs');
const table = JSON.parse(fs.readFileSync(path.join(__dirname,'first-nonmultiple-check.json'),'utf8'));
function key(pts){return JSON.stringify(pts.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]));}
function audit(z,pts){
  const axis=[1,...pts.filter(p=>p[1]===0).map(p=>p[0])].sort((a,b)=>a-b);
  const trans=[0,1,...pts.filter(p=>p[1]===1).map(p=>p[0])].sort((a,b)=>a-b);
  if(z.method==='axis cutoff'){
    if(axis.length>4||z.N!==4*Math.max(...axis))throw Error('axis lemma');
    return;
  }
  const r=rectProof(axis,trans,z.N,256);
  const systems=r.rows.flatMap(w=>w.ledger).reduce((n,v)=>n+v[1],0);
  const bits=2*Math.max(...r.rows.map(w=>w.ledger.at(-1)[0]));
  if(!r.closed||r.rows.length!==z.phases||systems!==z.systems||bits!==z.precision)throw Error('rectangle '+key(pts));
}
function extend(points,N){
  const all=[];for(let i=2;i<=N;i++)for(let j=0;j<=1;j++)
    if(!points.some(p=>p[0]===i&&p[1]===j))all.push(key([...points,[i,j]]));
  return all;
}
audit(table.root,[]);
const first=new Set(extend([],table.root.N)),second=new Set();
for(const z of table.four){
  if(!first.delete(key([z.added])))throw Error('fourth position');
  audit(z,[z.added]);for(const k of extend([z.added],z.N))second.add(k);
}
if(first.size)throw Error('uncovered fourth position');
for(const z of table.five){if(!second.delete(key(z.added)))throw Error('fifth positions');audit(z,z.added);}
if(second.size)throw Error('uncovered fifth positions');
const bounds=[table.root.N,Math.max(...table.four.map(z=>z.N)),Math.max(...table.five.map(z=>z.N))];
bounds.push(4*bounds[2]);
console.log(JSON.stringify({fourth:bounds[0],fifth:bounds[1],sixth:bounds[2],seventh:bounds[3],pairs:table.five.length}));
