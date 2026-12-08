'use strict';
const {cyclicPinField}=require('../five-intermediate-chords/cyclic-field.js');
const {lowChordBank}=require('../five-low-chord/low-bank.js');
const {lowChordIntervalGraph}=require('../five-low-chord/low-bank-graph.js');
const {gradeLowSeed}=require('../five-low-chord/low-seed-grade.js');
const {integerPolynomials}=require('../verify_eight_seven_chords.js');
const {realAlgebraicBoxes}=require('../two_triangle_real_algebraic.js');
const gcd=(a,b)=>b?gcd(b,a%b):a,mod=(z,n)=>(z%n+n)%n;
function shapes(model,rows){const P=model===0?[[0,0],[1,0],[-1,0],[0,1],[0,-1]]:[[0,0],[-1,0],[1,0],[-1,1],[0,1]],bank=new Map;
 for(const [i,z] of rows.entries()){if(!z.trials||z.trials.some(t=>t.upper<17))continue;const {N,a,b}=z;for(let k=1;k<N;k++)if(gcd(k,N)===1){
  const S=P.map(([x,y])=>mod(k*(x*a+y*b),N)),possible=[];for(const shift of S)for(const sign of [-1,1])possible.push(S.map(t=>mod(sign*(t-shift),N)).sort((a,b)=>a-b));possible.sort((x,y)=>x.find((t,i)=>t!==y[i])-y[x.findIndex((t,i)=>t!==y[i])]);const indices=possible[0],key=N+':'+indices.join();
  if(!bank.has(key))bank.set(key,{order:N,indices,bindings:[]});bank.get(key).bindings.push([i,k]);
 }}return [...bank.values()];}
function physical(row){const K=cyclicPinField(row.order,row.indices);if(K.old.length!==6)throw Error('six old lengths required');const B=lowChordBank(row.order,0,K,integerPolynomials,realAlgebraicBoxes),sites=B.sites.filter((p,i)=>i<5||p.fresh<=2),r=gradeLowSeed(B,sites.map(p=>p.iv),5,lowChordIntervalGraph);return {...row,calibrated:sites.length,maximum:r.max,compatibleSubsets:r.nodes,bad:r.bad};}
module.exports={shapes,physical};
if(require.main===module){const fs=require('fs'),[m,file,b,e,out]=process.argv.slice(2);fs.writeFileSync(out,JSON.stringify(shapes(Number(m),JSON.parse(fs.readFileSync(file)).records).slice(+b,+e).map(physical))+'\n');}
