// Replay the original 90 certificates after projecting the formal H-coordinate to zero.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const packet=JSON.parse(readFileSync(new URL('three-active-interval-certificates.json',import.meta.url),'utf8')).finite;
const zero=Array(7).fill(0),unit=i=>zero.map((_,j)=>Number(i===j));
const add=(...v)=>zero.map((_,i)=>v.reduce((s,w)=>s+w[i],0));
const neg=v=>v.map(x=>-x), key=v=>v.join(',');
function physical(order){
  const U=[0,1,2].map(unit),P=[3,4,5].map(unit),one=unit(6), rows=new Set();
  function insert(v){rows.add(key(v));rows.add(key(add(v,v)));}
  insert(zero);
  for(const v of [...U,...P])insert(neg(v));
  for(let i=0;i<3;i++) {
    const j=(i+1)%3,k=(i+2)%3;
    insert(add(U[i],neg(U[j]),neg(U[k]),one,one));
    insert(add(U[i],neg(P[i]),neg(P[i])));
    insert(add(P[i],neg(U[i]),one));
  }
  const lower=[0,1,2].map(i=>[U[(i+2)%3]]),start=[];
  for(const c of order){
    const i='ABC'.indexOf(c.toUpperCase()),j=(i+1)%3,k=(i+2)%3;
    if(c===c.toUpperCase())start[i]=lower[i].slice();
    else lower[i].push(...start[i].map(v=>add(v,U[i],neg(P[i]))));
    lower[j].push(...lower[k].map(v=>add(v,P[i])));
  }
  for(let j=0;j<3;j++)for(const v of lower[j])insert(add(v,neg(U[j]),neg(U[(j+2)%3])));
  return rows;
}
function interleave(order='',used=new Set()){
  if(order.length===6)return [order];
  return [...'ABCabc'].filter(c=>!used.has(c)&&(c===c.toUpperCase()||used.has(c.toUpperCase()))).flatMap(c=>interleave(order+c,new Set([...used,c])));
}
const orders=interleave();assert.equal(orders.length,90);assert.equal(Object.keys(packet).length,90);
let checkedTerms=0,minConstant=Infinity,maxConstant=0;
for(const order of orders){
  const rows=physical(order),[constant,terms]=packet[order],aggregate=zero.slice();
  for(const [mult,...original] of terms){
    const v=original.filter((_,i)=>i!==6);
    assert(Number.isInteger(mult)&&mult>0&&rows.has(key(v)),order);
    for(let i=0;i<7;i++)aggregate[i]+=mult*v[i];
    checkedTerms++;
  }
  assert.deepEqual(aggregate,[0,0,0,0,0,0,constant]);assert(constant>0);
  minConstant=Math.min(minConstant,constant);maxConstant=Math.max(maxConstant,constant);
}
console.log(JSON.stringify({orders:orders.length,checkedTerms,minConstant,maxConstant,physicalCoordinates:'three inner sizes and three marked horizontal degrees'}));
