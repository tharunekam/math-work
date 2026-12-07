import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
function maskedTwenty() {
  const table=new Uint8Array(1<<20);
  const populations=new Uint8Array(1<<20);
  for(let m=1;m<table.length;m++){
    populations[m]=populations[m>>1]+(m&1);
    let start=0,step=0;
    for(let d=1;3*d<20;d++){
      const ends=m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d));
      if(ends){start=ends&-ends;step=d;break;}
    }
    if(!start){table[m]=populations[m];continue;}
    table[m]=Math.max(...[0,1,2,3].map(i=>table[m^(start<<(i*step))]));
  }
  return table;
}
function enumeratePrefixPlan(key,table,caps,budget=2400) {
  const rules=Array.from({length:45},(_,j)=>Array.from(
    {length:Math.min(Math.floor(j/2),44-j)},(_,i)=>{
      const d=i+1;
      return [[0,1,2].reduce((m,k)=>m|(1n<<BigInt(j-d*k)),0n),1n<<BigInt(j+d)];
    }));
  const flags=Array.from({length:46},(_,j)=>1n<<BigInt(j));
  const lows=flags.map(b=>b-1n);
  function advance(w,j,b) {
    for(const [test,drop] of rules[j])if((test&w)===test)b|=drop;
    return b;
  }
  function score(n,m) {
    const full=Math.floor(n/20), rem=n%20;
    let front=0,back=0,z=m;
    for(let i=0;i<full;i++){front+=table[Number(z&lows[20])];z>>=20n;}
    if(rem)front+=table[Number(z&lows[rem])];
    z=m;
    if(rem){back+=table[Number(z&lows[rem])];z>>=BigInt(rem);}
    for(let i=0;i<full;i++){back+=table[Number(z&lows[20])];z>>=20n;}
    return Math.min(front,back);
  }
  let words=0,visits=0;
  // A leaf records an ordinary-kernel evaluation; inner nodes use the original split theorem.
  function visit(j,past,banned,need){
    visits++;
    if(need===0){words++;return [71,1,0];}
    const n=45-j;
    if(!n||caps[n]<need||score(n,lows[n]^(banned>>BigInt(j)&lows[n]))<need)return [1,1,0];
    const off=visit(j+1,past,banned,need);
    let cost=off[0]+1,leaves=off[1],joins=off[2]+1;
    if(!(banned&flags[j])){
      const w=past|flags[j],on=visit(j+1,w,advance(w,j,banned),need-1);
      cost+=on[0];leaves+=on[1];joins+=on[2];
    }
    return cost>budget ? [cost,leaves,joins] : [cost,1,0];
  }
  let banned=0n,points=0;
  for(let j=0;j<12;j++) if(BigInt(key)&flags[j]){banned=advance(BigInt(key),j,banned);points++;}
  const [weight,ground,joins]=visit(12,BigInt(key),banned,21-points);
  return {key,words,visits,weight,ground,joins};
}

const expected=JSON.parse(readFileSync(new URL("./plan.json",import.meta.url),"utf8"));
const original=readFileSync(new URL("../population21-front12.tsv",import.meta.url),"utf8")
  .trim().split("\n").map(row=>row.trim().split(/\s+/).map(Number));
const caps=JSON.parse(readFileSync(new URL("../../checker/forward-capacities-45.json",import.meta.url),"utf8")).capacities;
const table=maskedTwenty();
let offset=0;
for(const row of expected.keys) {
  assert.equal(row.ground_start,offset);
  if(row.obstruction===null) {
    const actual=enumeratePrefixPlan(row.key,table,caps,expected.budget);
    for(const [name,value] of Object.entries(actual))assert.equal(value,row[name]);
    assert.deepEqual([actual.words,actual.visits],original[row.key].slice(1,3));
    offset+=actual.ground;
  } else {
    const step=Math.floor(row.obstruction/12),start=row.obstruction%12;
    assert.ok(step>0 && start+3*step<12);
    assert.ok([0,1,2,3].every(k=>row.key & (1<<(start+k*step))));
    assert.equal(row.obstruction,original[row.key][4]);
  }
  assert.equal(row.ground_stop,offset);
}
assert.equal(offset,expected.totals.ground);
assert.deepEqual(expected.shards.flatMap(s=>Array.from({length:s.stop-s.first},(_,j)=>s.first+j)),
  Array.from({length:offset},(_,j)=>j));
console.log(JSON.stringify(expected.totals));
