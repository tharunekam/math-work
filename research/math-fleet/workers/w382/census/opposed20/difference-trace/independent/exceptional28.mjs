import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

const bytes=readFileSync(new URL('../../../population21/population21-01.uleb128',import.meta.url));
assert.equal(createHash('sha256').update(bytes).digest('hex'),
  '79d893c749dbc21cb0797ceedfd89b0a95bcb119c9f17c7e9d1951387a06d224');
const bits=(xs,origin)=>xs.reduce((w,x)=>w|(1n<<BigInt(x-origin)),0n);
const present=(word,required)=>(word&required)===required;
const full=(1n<<45n)-1n;
const aps=[];
for (let d=1;3*d<90;d++) for (let a=0;a+3*d<90;a++) {
  const sites=[a,a+d,a+2*d,a+3*d];
  aps.push({d,ls:sites.filter(i=>i<45),rs:sites.filter(i=>i>=45)});
}

const caps=new Uint8Array(65536);
const inside=[];
for (let a=0;a<16;a++) for(let d=1;a+3*d<16;d++) inside.push([a,a+d,a+2*d,a+3*d].map(i=>1<<i));
for (let w=1;w<caps.length;w++) {
  const ap=inside.find(row=>row.every(bit=>bit&w));
  caps[w]=ap?Math.max(...ap.map(bit=>caps[w^bit])):caps[w&(w-1)]+1;
}
function capacity(word) {
  const value=Number(word);
  const cap=(i,n=16)=>caps[Math.floor(value/2**i)&((1<<n)-1)];
  return Math.min(cap(0)+cap(16)+cap(32,13),cap(0,13)+cap(13)+cap(29),
    cap(0,15)+cap(15,15)+cap(30,15),cap(0,14)+cap(14,15)+cap(29));
}
const anchors=Array.from({length:6},(_,a)=>{
  const left=bits([a,a+28],0),rightSites=[a+56,a+84],right=bits(rightSites,45),effects=[];
  for(const ap of aps) {
    if(ap.rs.length<2 || (ap.d>=28 && ap.ls.length===2))continue;
    const undecided=ap.rs.filter(i=>!rightSites.includes(i));
    if(undecided.length<=1)effects.push([bits(ap.ls,0),bits(undecided,45)]);
  }
  return {left,right,effects};
});
function possibleAnchors(word) {
  if(!anchors.some(row=>present(word,row.left)))return [];
  let blocked=0n;
  for(let d=1n;d<=22n;d++)blocked|=((word&(word>>d)&(word>>(2n*d)))<<(3n*d))>>45n;
  return anchors.filter(anchor=>{
    if(!present(word,anchor.left)||(blocked&anchor.right))return false;
    let off=blocked;
    for(const [condition,ban] of anchor.effects)if(present(word,condition)){
      if(!ban)return false;
      off|=ban;
    }
    return !(off&anchor.right) && capacity(full^off)>=20;
  });
}

const rules=aps.filter(ap=>ap.d<=27 && ap.rs.length).sort((a,b)=>a.rs.length-b.rs.length)
  .map(ap=>({left:bits(ap.ls,0),right:bits(ap.rs,45),sites:ap.rs.map(i=>1n<<BigInt(i-45))}));
function count(word) {
  let total=0;
  for(let x=word;x;x&=x-1n)total++;
  return total;
}
const boards=new Set();
let nodes=0;
function solve(word,possible) {
  let domain=full;
  const active=[];
  for(const rule of rules)if(present(word,rule.left)){
    if(rule.sites.length===1)domain&=~rule.right;
    else active.push(rule);
  }
  const edges=active.filter(r=>present(domain,r.right));
  function finish(current,choices,drops) {
    if(!drops){boards.add(String(word|(current<<45n)));return;}
    for(let x=choices;x;x&=x-1n){const b=x&-x;finish(current^b,x^b,drops-1);}
  }
  function search(current,locked,drops) {
    nodes++;
    let pivot,options;
    for(;;){
      let smallest=5,packing=0n,bound=0,unit=false;
      pivot=null;
      for(const edge of edges){
        if(!present(current,edge.right))continue;
        const free=edge.right&~locked;
        if(!free)return;
        if(!(free&(free-1n))){
          if(!drops)return;
          current^=free;drops--;unit=true;break;
        }
        if(!(packing&free)){packing|=free;if(++bound>drops)return;}
        const size=count(free);
        if(size<smallest){smallest=size;pivot=edge;options=free;}
      }
      if(!unit)break;
    }
    if(!pivot){finish(current,current&~locked,drops);return;}
    // Siblings are disjoint: retain all previously offered deletion sites.
    for(const bit of pivot.sites)if(options&bit){
      search(current^bit,locked,drops-1);
      locked|=bit;
    }
  }
  for(const anchor of possible){
    assert(present(domain,anchor.right));
    search(domain,anchor.right,count(domain)-20);
  }
}
let left=14186300834743,delta=0,multiplier=1,words=0,admitted=0,pins=0;
for(const byte of bytes){
  delta+=(byte&127)*multiplier;
  if(byte&128){multiplier*=128;continue;}
  left+=delta;delta=0;multiplier=1;words++;
  const word=BigInt(left),choices=possibleAnchors(word);
  if(choices.length){admitted++;pins+=choices.length;solve(word,choices);}
}
assert.equal(words,1048576);
assert.equal(left,19183617641757);
assert.equal(admitted,447659);
assert.equal(pins,602028);
assert.equal(nodes,21493672);
assert.deepEqual([...boards],['1149720952356383698654658999']);
console.log(JSON.stringify({words,admitted,pins,nodes,boards:[...boards]}));
