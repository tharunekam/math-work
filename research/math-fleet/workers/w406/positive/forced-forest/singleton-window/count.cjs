#!/usr/bin/env node
"use strict";
// Count original prime-47 price rows admitting the one-step rational witness
// z=H=b+1, rate=cost=2/b. The existing degree stream is consumed unchanged.
const fs = require("node:fs"), path = require("node:path");
const directory = path.resolve(process.argv[2]);
const {DegreeReader} = require(path.join(directory,"47-degree-replay.cjs"));
const {K,budget} = require(path.join(directory,"high_horizon.cjs"));
const packet = fs.readFileSync(path.join(directory,"47-degree-v2.lean"),"utf8");
const meta = JSON.parse(fs.readFileSync(path.join(directory,"47-degree-v2-cursors.json"),"utf8"));
const reader = new DegreeReader(packet,meta);
const stack = [[{level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},null]];
const result = {states:0,price_rows:0,existing_leaf_prices:0,zero_leaf_prices:0,
  eligible:0,zero:0,eligible_closed_rows:0,zero_closed_rows:0,eligible_z_equals_b_plus_1:0,
  zero_z_equals_b_plus_1:0,eligible_nonleaf:0,closed_by_exponent:{},positive:0,examples:[]};
while(stack.length) {
  const [st,prior]=stack.pop(), row=reader.step(st,prior);
  ++result.states;
  if(row.terminal) continue;
  ++result.price_rows;
  const leaf=!row.children.length;
  if(leaf) {++result.existing_leaf_prices;if(st.c===0)++result.zero_leaf_prices;}
  const b=BigInt(st.b),z=b+1n,B=2n*K(st);
  if((b%2n)!==1n || b<3n || BigInt(st.D)>=B) throw Error("unexpected state invariants");
  const exponent=[2,3,5,7,13,17,19,31,61,89,107,127,521].find(e=>(1n<<BigInt(e))-1n>=z);
  const prices=Array(st.X.length+1).fill(2n);
  if(budget(st,B,b,z,z,exponent,prices)){
    ++result.eligible;
    if(st.c===0) ++result.zero;else ++result.positive;
    if(leaf) {++result.eligible_closed_rows;if(st.c===0)++result.zero_closed_rows;}
    else ++result.eligible_nonleaf;
    if(BigInt(row.z)===z) {++result.eligible_z_equals_b_plus_1;if(st.c===0)++result.zero_z_equals_b_plus_1;}
    result.closed_by_exponent[exponent]=(result.closed_by_exponent[exponent]||0)+1;
    if(result.examples.length<8)result.examples.push({st,exponent,old_cutoff:row.z,children:row.children.length});
  }
  for(let i=row.children.length-1;i>=0;--i)stack.push([row.children[i],row.z]);
}
if(result.states!==369516 || result.price_rows!==278368 || reader.bit!==meta.cut_bits ||
  reader.byte!==meta.sparse_bytes || reader.next!==-1) throw Error("stream census incomplete");
console.log(JSON.stringify({...result,cursor:reader.position()},null,2));
