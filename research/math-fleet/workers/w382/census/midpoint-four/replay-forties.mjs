import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {prepareRight,maskedTwenty,reverse45} from "../midpoint-four-five/replay.mjs";
import {extensionsWithFour} from "./extend-four.mjs";
function read(p) {return JSON.parse(readFileSync(new URL(p,import.meta.url),"utf8"))}
const solve=prepareRight(maskedTwenty());
const at21=extensionsWithFour(read("./rank-17.json").words).extensions;
const at22=extensionsWithFour(read("../midpoint-three/lean/catalogues.json").suffix18).extensions;
const expected=read("./forties.json");
let visited=0;
const positive=[];
for(const r of at21) {
  const run=solve(reverse45(BigInt(r)),19);
  visited+=run.nodes;
  if(!run.words.length)continue;
  const boards=run.words.map(([l,k])=>{
    assert.equal(k,19);
    const w=(BigInt(r)<<45n)|reverse45(BigInt(l));
    for(let d=1n;3n*d<90n;d++)assert.equal(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)),0n);
    return String(w);
  });
  positive.push({right:r,boards});
}
assert.deepEqual(positive,expected.rank21);
assert.equal(visited,expected.summary.opposite_19_search_nodes);
let negativeStates=0;
const margins=[];
for(const right of at22) {
  let accepted=false;
  for(let k=19;k>=11;k--){
    const r=solve(reverse45(BigInt(right)),k);negativeStates+=r.nodes;
    if(!r.words.length)continue;
    const maximum=Math.max(...r.words.map(x=>x[1]));
    const answers=r.words.filter(x=>x[1]===maximum).map(x=>Number(reverse45(BigInt(x[0])))).sort((a,b)=>a-b);
    margins.push({right,maximum,answers});
    accepted=true;break;
  }
  assert.ok(accepted);
}
const original=read("./rank22-opposite-capacities.json");
assert.deepEqual(margins,original.rows);
assert.equal(negativeStates,original.states);
const attain22=margins.filter(x=>x.maximum===18).flatMap(x=>x.answers.map(l=>String((BigInt(x.right)<<45n)|BigInt(l))));
assert.deepEqual(attain22,expected.rank22);
assert.equal(new Set([...positive.flatMap(r=>r.boards),...attain22]).size,61);
console.log(JSON.stringify(expected.summary,null,2));
