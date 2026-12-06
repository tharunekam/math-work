#!/usr/bin/env node
"use strict";
// Compare modular subset-product exclusions for the registered special congruence 6P-1 = 1 modulo 2^21.
const fs = require("node:fs"), path = require("node:path");
const directory = path.resolve(process.argv[2]);
const {DegreeReader} = require(path.join(directory,"47-degree-replay.cjs"));
const {K,budget} = require(path.join(directory,"high_horizon.cjs"));
const packet = fs.readFileSync(path.join(directory,"47-degree-v2.lean"),"utf8");
const meta = JSON.parse(fs.readFileSync(path.join(directory,"47-degree-v2-cursors.json"),"utf8"));
const reader = new DegreeReader(packet,meta);
const stack = [[{level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},null]];
const moduli=[4,8,16,32,64,128,256];
const targets=moduli.map(m=>{for(let a=1;a<m;a+=2)if(3*a%m===1)return a;throw Error("no inverse");});
const byModulus=Object.fromEntries(moduli.map(m=>[m,{rows:0,recursive_calls:0,full_product_leaves:0}]));
const result={states:0,price_rows:0,zero_slow_rows:0,old_recursive_calls:0,old_product_leaves:0,byModulus};
function impossible(xs,m,target){
  const residues=[1],seen=new Uint8Array(m);seen[1]=1;
  for(const f of xs){
    const n=residues.length, a=Number(BigInt(f)%BigInt(m));
    for(let i=0;i<n;i++){
      const k=residues[i]*a%m;
      if(k===target)return false;
      if(!seen[k]){seen[k]=1;residues.push(k);}
    }
  }
  return true;
}
function cost(xs,hi){
  let calls=0, leaves=0;
  function visit(i,p){
    ++calls;
    if(i===xs.length){++leaves;return;}
    visit(i+1,p);
    const q=p*BigInt(xs[i]);
    if(6n*q-1n<=hi)visit(i+1,q);
  }
  visit(0,1n);
  return [calls,leaves];
}
while(stack.length){
  const [st,prior]=stack.pop(),row=reader.step(st,prior);++result.states;
  if(row.terminal)continue;
  ++result.price_rows;
  const hi=BigInt(row.H)>BigInt(row.z)-1n ? BigInt(row.H) : BigInt(row.z)-1n;
  if(st.c===0&&hi>=2097152n){
    ++result.zero_slow_rows;
    const [calls,leaves]=cost(st.X,hi);
    result.old_recursive_calls+=calls;result.old_product_leaves+=leaves;
    let priorBlock=false;
    for(let i=0;i<moduli.length;i++){
      const m=moduli[i];
      if(priorBlock||impossible(st.X,m,targets[i])){
        priorBlock=true;const entry=byModulus[m];
        ++entry.rows;entry.recursive_calls+=calls;entry.full_product_leaves+=leaves;
      }
    }
  }
  for(let i=row.children.length-1;i>=0;--i)stack.push([row.children[i],row.z]);
}
if(result.states!==369516 || result.price_rows!==278368 || reader.bit!==meta.cut_bits ||
  reader.byte!==meta.sparse_bytes || reader.next!==-1) throw Error("stream census incomplete");
console.log(JSON.stringify({...result,cursor:reader.position()},null,2));
