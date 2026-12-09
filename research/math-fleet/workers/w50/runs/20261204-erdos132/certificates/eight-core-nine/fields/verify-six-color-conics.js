'use strict';
const fs = require('fs');
const path = require('path');
const P = require('../moving/polynomial.js');
const {chart} = require('../moving/conic-charts.js');
const {observerProjection} = require('../moving/observer-projection.js');
const {conicBounds} = require('./conic-radical-palettes.js');
const {smallFactors} = require('../../nine-core-nine/fields/moving-factorization.js');
const {candidates, grade} = require('../../ten-core-nine/fields/modular-observers.js');
const {verifyFibers} = require('../../ten-core-nine/fields/fiber-identities.js');
function splitAll(polys,P){const {gcd,quotient,radical}=P;const keys=new Map();for(let x of polys){let f=radical(x.map(BigInt));if(f.length>1)keys.set(f.join(','),f)}const rows=[...keys.values()].sort((a,b)=>a.length-b.length);let bins=[];for(const h of rows){let f=h;const next=[];for(let j=0;j<bins.length;j++){const q=bins[j];if(f.length<=1){next.push(...bins.slice(j));break}const g=gcd(f,q);if(g.length<=1){next.push(q);continue;}next.push(g);const r=quotient(q,g);if(r.length>1)next.push(r);f=quotient(f,g);}if(f.length>1)next.push(f);bins=next;}return bins;}
function makeRecord(q,old){const lc=q.at(-1);function frac(a,b){let x=a<0n?-a:a,y=b<0n?-b:b;while(y){[x,y]=[y,x%y];}if(b<0n)x=-x;a/=x;b/=x;return b===1n?String(a):String(a)+'/'+String(b);}function rem(p){p=p.slice();let d=1n;while(p.length>=q.length){const k=p.length-q.length,u=p.at(-1);p=p.map(v=>v*lc);d*=lc;for(let j=0;j<q.length;j++)p[j+k]-=u*q[j];while(p.length&&p.at(-1)===0n)p.pop();}return Array.from({length:q.length-1},(_,i)=>frac(p[i]||0n,d))}return {f:q.map(x=>frac(x,lc)),lengths:old.map(rem)};}
function gradeOne(q,pattern,old,candidates,verifyFibers,grade,full=false){const rec=makeRecord(q,old);let start=1009;for(let k=0;k<80;k++){const c=candidates(pattern,rec,start);let checked;try{checked=verifyFibers(pattern,rec,c);}catch(err){if(!/collid|collapsed|residue mismatch|singular modular divisor/.test(err.message))throw err;start=c.p+2;continue;}const hist=grade(c,full?c.nonpins.length+8:19);if(full)return {q:q.join(','),maxOrder:Math.max(...Object.keys(hist).map(Number)),large:Object.fromEntries(Object.entries(hist).filter(([n])=>Number(n)>=19))};return {q:q.join(','),prime:c.p,root:c.z,basis:c.basis,outsiders:c.nonpins.length,injectivity:checked,maxThrough19:Math.max(...Object.keys(hist).map(Number)),order19:hist[19]??null};}throw Error('no faithful reduction for '+q);}
function replay(id,pattern) {
  const model=chart(id,pattern);
  const projection=observerProjection(model);
  const {rational, radicals}=conicBounds(model,projection);
  const supports=[...rational.exceptional,...radicals.supports];
  const factors=new Map();
  for(const cell of splitAll(supports,P))for(const q of smallFactors(cell))factors.set(q.join(','),q);
  const order=[...factors.keys()].sort((a,b)=>a.split(',').length-b.split(',').length||a.localeCompare(b));
  const fields=order.map(k=>gradeOne(factors.get(k),pattern,model.old,candidates,verifyFibers,grade));
  const above19=fields.filter(f=>f.order19).map(f=>gradeOne(factors.get(f.q),pattern,model.old,candidates,verifyFibers,grade,true));
  return {above19,projection:projection.supports.length,rationalMaximum:rational.max,
    conjugateOrbits:radicals.results.length,radicalDegeneracies:radicals.supports.length,
    commonRadicalBoards:radicals.results.map(x=>x.universal),fields};
}
if(require.main===module){
  const catalogue=process.argv[2],id=Number(process.argv[3]);
  if(![788,858,913,1235].includes(id))throw Error('give catalogue folder and row 788, 858, 913 or 1235');
  const rows=JSON.parse(fs.readFileSync(path.join(catalogue,'certificates/L8.json'),'utf8')).patterns;
  const {fields,above19,...summary}=replay(id,rows[id]);
  const fullFile=path.join(__dirname,'conic-orders-above-19.json');
  if(JSON.stringify(JSON.parse(fs.readFileSync(fullFile,'utf8'))[id])!==JSON.stringify(above19))throw Error('full range receipt mismatch');
  for(let k=0;k<fields.length;k+=48){
    const file=path.join(__dirname,'conic-'+id+'-fields-'+Math.floor(k/48)+'.json');
    if(JSON.stringify(JSON.parse(fs.readFileSync(file,'utf8')))!==JSON.stringify(fields.slice(k,k+48)))throw Error('receipt mismatch '+file);
  }
  console.log(JSON.stringify({id,...summary,numberFields:fields.length,
    order19:fields.filter(x=>x.order19).map(x=>({q:x.q,...x.order19}))}));
}
module.exports={replay,makeRecord,gradeOne,splitAll};
