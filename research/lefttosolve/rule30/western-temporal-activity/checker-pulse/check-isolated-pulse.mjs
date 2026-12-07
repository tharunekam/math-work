import assert from "node:assert/strict";
const width=9, size=1<<width, mask=size-1;
function shift(s,b,e){return (((s<<1)|b)^(s|(s>>>1)|(e<<(width-1))))&mask;}
function truth(s,b,e){
  const x=j=>j<0?b:j>=width?e:(s>>>j)&1;
  let y=0;
  for(let j=0;j<width;j++){
    const word=4*x(j-1)+2*x(j)+x(j+1);
    y|=((30>>>word)&1)<<j;
  }
  return y;
}
const states=Array.from({length:size},(_,s)=>s);
for(const s of states) for(const b of [0,1]) for(const e of [0,1]) assert.equal(shift(s,b,e),truth(s,b,e));
const word=[...Array(10).fill(0),1,...Array(20).fill(0)];
const counts=[size], meets=[];
let reach=new Set(states);
const toHex=S=>[...S].reduce((x,s)=>x|(1n<<BigInt(s)),0n).toString(16);
const invariant=[toHex(reach)];
for(const b of word){
  const next=new Set;
  for(const s of reach) {next.add(shift(s,b,0)); next.add(shift(s,b,1));}
  reach=next; counts.push(reach.size); invariant.push(toHex(reach));
}
assert([...reach].every(s=>(s&31)===21));
let bad=new Set(states.filter(s=>(s&31)!==21)); const backward=[bad.size];
for(const b of word.slice().reverse()){
  bad=new Set(states.filter(s=>bad.has(truth(s,b,0)) || bad.has(truth(s,b,1))));
  backward.push(bad.size);
}
assert.equal(bad.size,0);
for(const s of states.filter(s=>(s&31)===21))for(const e of [0,1])
  assert.equal(shift(s,0,e)&31,21);
for(const s of states.filter(s=>(s&7)===5))for(const e of [0,1])
  assert.equal(shift(s,0,e)&7,5);
let pulse=new Set(states.filter(s=>(s&31)===21)), signature=[];
for(let t=0;t<=4;t++){
  const low=Array.from(new Set([...pulse].map(s=>s&7)));assert.equal(low.length,1);signature.push(low[0]);
  pulse=new Set([...pulse].flatMap(s=>[truth(s,t===0?1:0,0), truth(s,t===0?1:0,1)]));
}
assert.deepEqual(signature,[5,4,6,3,5]);
console.log(JSON.stringify({width,word,forward_counts:counts,backward_bad_counts:backward,reachable_hex:invariant,signature},null,2));
