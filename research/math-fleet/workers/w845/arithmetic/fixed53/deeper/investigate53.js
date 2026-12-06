"use strict";

const fs = require("node:fs");
const {signRows,product} = require("./frozen-raw-search");
const {prepareAffine} = require("./prepared-affine-stage");

// Identifier i is the index obtained by ascending degree and ascending binary
// mask. Within a mask, bit zero refers to the smallest active row. A later
// split appends the actual sign bits, so its identifiers are order-independent.
function allDegree66(seed) {
  const fixed=signRows(seed,53), leaves=[];
  const signs=Array.from({length:10},()=>new Int8Array(67));
  const products=Array.from({length:10},()=>new Int32Array(67));
  for(let k=0;k<=9;++k)signs[k][0]=products[k][0]=1;
  function visit(n) {
    const old=Array(10).fill(0), active=[];
    let baseline=0;
    for(let k=1;k<=9;++k) {
      for(let j=1;k*j<n;++j)old[k]+=signs[k][j]*products[k-1][n-k*j];
      baseline+=old[k];
      if(n%k===0)active.push(k);
    }
    for(let mask=0;mask<(n<=53?1:2**active.length);++mask) {
      let coefficient=baseline;
      for(const [j,k] of active.entries()) {
        const s=n<=53?fixed[k-1][n/k]:((mask>>j)&1 ? -1 : 1);
        signs[k][n/k]=s;
        coefficient+=s;
      }
      if(Math.abs(coefficient)>1)continue;
      for(let k=1;k<=9;++k)
        products[k][n]=products[k-1][n]+old[k]+(n%k===0?signs[k][n/k]:0);
      if(n<66)visit(n+1);
      else leaves.push(signs.slice(1).map((row,i)=>
        Array.from(row.slice(1,1+Math.floor(66/(i+1))),s=>s===1?"+":"-").join("")));
    }
  }
  visit(1);
  if(leaves.length!==14106)throw Error("degree-66 tree mismatch");
  return leaves;
}

function decode(words, start, stop, code) {
  const out=words.slice();
  let position=0;
  for(let n=start+1;n<=stop;++n)for(let k=1;k<=9;++k)if(n%k===0) {
    const negative=Math.floor(code/2**position)%2;
    out[k-1]+=negative?"-":"+";
    ++position;
  }
  if(!Number.isSafeInteger(code)||code<0||code>=2**position)throw Error("invalid split code");
  return out;
}

function run(seed,request) {
  const leaves=allDegree66(seed), target=132;
  const bounds=[66,73,79];
  const {level=0,parts=1,shard=0,budget=40000,split=false}=request;
  if(!Number.isInteger(level)||level<0||level>2||split&&level===2)
    throw Error("unknown search level");
  if(!Number.isInteger(parts)||parts<1||!Number.isInteger(shard)||shard<0||shard>=parts ||
     !Number.isSafeInteger(budget)||budget<1)throw Error("invalid batch parameters");
  const inputs=request.ids || leaves.map((_,i)=>[i]);
  if(level!==0&&!request.ids)throw Error("later levels need explicit input IDs");
  const solve=prepareAffine(seed,bounds[level],target), unresolved=[], generated=[], positives=[];
  let covered=0,examined=0,closed=0,visits=0;
  for(const [ordinal,id] of inputs.entries()) {
    if(ordinal%parts!==shard)continue;
    if(!Array.isArray(id)||id.length!==level+1||!Number.isInteger(id[0])||
       id[0]<0||id[0]>=leaves.length)throw Error("bad checkpoint identifier");
    let words=leaves[id[0]];
    if(words.every((w,k)=>w.slice(0,Math.floor(60/(k+1)))===seed[k].slice(0,Math.floor(60/(k+1))))) {
      ++covered;
      continue;
    }
    for(let i=1;i<=level;++i)words=decode(words,bounds[i-1],bounds[i],id[i]);
    const children=[];
    const q=split ? solve(words,budget,bounds[level+1],bits=>children.push([...id,bits])) :
      solve(words,budget);
    ++examined;
    visits+=q.visited;
    if(q.rows) {
      const coefficients=product(signRows(q.rows,target),target);
      if(coefficients.some(c=>Math.abs(c)>1))throw Error("invalid reported witness");
      positives.push({id,rows:q.rows});
    } else if(!q.complete) {
      // Discard every partial child list. A future run must repeat the parent.
      unresolved.push(id);
    } else if(children.length) {
      generated.push(...children);
    } else {
      ++closed;
    }
  }
  return {level,parts,shard,budget,split,covered,examined,closed,visits,unresolved,generated,positives};
}

if(require.main===module) {
  const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).rows;
  const request=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
  console.log(JSON.stringify(run(seed,request)));
}
module.exports={run,allDegree66,decode};
