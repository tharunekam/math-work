"use strict";

// node verify-complete60.js finite131.json [shard number 0..3]
// Omit the shard argument for one complete run.
const fs = require("node:fs");
const {prepareAffine} = require("./prepared-affine");
const {signRows} = require("./frozen-raw-search");
const seed = JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const shard = process.argv[3] === undefined ? null : Number(process.argv[3]);
if (shard !== null && (!Number.isInteger(shard) || shard < 0 || shard >= 4))
  throw Error("expected one of four shard indices");
const fixed = signRows(seed.rows,60);
const solve = prepareAffine(seed.rows,73,132);
const partial = Array.from({length:10},()=>new Int32Array(74));
const signs = Array.from({length:10},()=>new Int8Array(74));
const layer = new Int32Array(74);
for (let k=0;k<=9;++k) partial[k][0]=signs[k][0]=1;
let leafIndex=0, solved=0, visits=0;

function enumerate(n) {
  const old = Array(10).fill(0), active=[];
  let baseline=0;
  for (let k=1;k<=9;++k) {
    for (let j=1; j*k<n; ++j)
      old[k]+=signs[k][j]*partial[k-1][n-j*k];
    baseline+=old[k];
    if (n%k===0) active.push(k);
  }
  const choices=n<=60 ? 1 : 2**active.length;
  for (let mask=0;mask<choices;++mask) {
    let coefficient=baseline;
    for (const [i,k] of active.entries()) {
      const sign=n<=60 ? fixed[k-1][n/k] : (mask>>i)&1 ? -1 : 1;
      signs[k][n/k]=sign;
      coefficient+=sign;
    }
    if (Math.abs(coefficient)>1) continue;
    ++layer[n];
    for (let k=1;k<=9;++k) {
      const fresh=n%k===0 ? signs[k][n/k] : 0;
      partial[k][n]=partial[k-1][n]+old[k]+fresh;
    }
    if(n<73) {enumerate(n+1);continue;}
    const index=leafIndex++;
    if(shard!==null && index%4!==shard)continue;
    const words=signs.slice(1).map((row,k)=>
      Array.from(row.slice(1,1+Math.floor(73/(k+1))),v=>v===1?"+":"-").join(""));
    const result=solve(words);
    if(!result.complete||result.rows)throw Error("unexpected incomplete or positive subtree");
    ++solved;
    visits+=result.visited;
  }
}
enumerate(1);
const expected=[2612433,2486146,2742457,1671064];
const expectedVisits=shard===null ? expected.reduce((a,b)=>a+b,0) : expected[shard];
const layerCounts=Array.from(layer.slice(60));
if (JSON.stringify(layerCounts)!=="[1,1,1,6,30,42,290,366,1662,3145,6503,5102,85536,18885]" ||
    visits!==expectedVisits)throw Error("regression count failed");
console.log(JSON.stringify({held:60,target:132,shard,layerCounts,solved,visits,exists:false}));
