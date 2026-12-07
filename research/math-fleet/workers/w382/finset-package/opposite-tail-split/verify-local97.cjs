'use strict';
const assert = require('node:assert/strict');
const receipt = require('./local97.json');

function nearWitness(width,w,maxK){
 const out=[];for(let i=0;i<width;i++)if(!(w&(1n<<BigInt(i))))out.push(i);
 const pairs=new Map();
 for(let d=1;3*d<width;d++)for(let a=0;a+3*d<width;a++){
   const bits=[a,a+d,a+2*d,a+3*d].reduce((s,i)=>s|(1n<<BigInt(i)),0n), misses=bits&~w;
   if(!misses)throw Error('invalid seed');
   const groups=pairs.get(misses)||[];groups.push(bits&w);pairs.set(misses,groups);
 }
 const result=[];
 for(let k=1;k<=maxK;k++){
  let cases=0,possible=0,example=null;const newSites=[];
  function choose(pos,mask){
   if(newSites.length<k){for(let i=pos;i<=out.length-k+newSites.length;i++){const bit=1n<<BigInt(out[i]);newSites.push(bit);choose(i+1,mask|bit);newSites.pop();}return;}
   cases++;const guards=[];
   for(let s=mask;s;s=(s-1n)&mask){const e=pairs.get(s);if(e)for(const req of e)guards.push(req);}
   function hit(removed,left){
    let edge=null;for(const g of guards)if(!(removed&g)){edge=g;break;}
    if(edge===null)return removed;if(!left)return null;
    for(let bits=edge;bits;bits&=bits-1n){const r=hit(removed|(bits&-bits),left-1);if(r!==null)return r;}return null;
   }
   const sol=hit(0n,k);if(sol!==null){possible++;if(!example)example={add:String(mask),remove:String(sol)};}
  }
  choose(0,0n);result.push({k,cases,possible,example});
 }
 return result;
}

function nearByDeletions(width,w,kmax){
 const marked=[],holes=[];
 for(let i=0;i<width;i++)((w&(1n<<BigInt(i)))?marked:holes).push(i);
 const map=new Map(marked.map((x,i)=>[x,i])),hm=new Map(holes.map((x,i)=>[x,i]));
 const hit=marked.map(()=>[]),target=[],blocked=new Int16Array(holes.length),bits=Array.from({length:width},(_,i)=>1n<<BigInt(i));
 for(let d=1;3*d<width;d++)for(let a=0;a+3*d<width;a++){
   const e=[a,a+d,a+2*d,a+3*d],outside=e.filter(p=>!map.has(p));if(outside.length!==1)continue;
   const j=hm.get(outside[0]),n=target.length;target.push(j);blocked[j]++;for(const p of e)if(map.has(p))hit[map.get(p)].push(n);
 }
 const deleted=new Uint8Array(target.length);
 let available=Array.from(blocked).filter(n=>n===0).length;
 const result=[];
 for(let k=1;k<=kmax;k++){
  let cases=0,possible=0,boards=0,first=null;
  function walk(start,left,base){
   if(left){for(let i=start;i<=marked.length-left;i++){
     for(const t of hit[i])if(deleted[t]++===0){const q=target[t];if(--blocked[q]===0)available++;}
     walk(i+1,left-1,base^bits[marked[i]]);
     for(const t of hit[i])if(--deleted[t]===0){const q=target[t];if(blocked[q]++===0)available--;}
   }return;}
   cases++;if(available<k)return;possible++;
   const s=[];for(let j=0;j<holes.length;j++)if(!blocked[j])s.push(holes[j]);
   function add(start,left,board){
    if(!left){boards++;if(!first)first=String(board);return;}
    for(let j=start;j<=s.length-left;j++){const x=board|bits[s[j]];let free=true;
     for(let d=1n;3n*d<BigInt(width);d++)if(x&(x>>d)&(x>>(2n*d))&(x>>(3n*d))){free=false;break;}
     if(free)add(j+1,left-1,x);
    }
   }add(0,k,base);
  }walk(0,k,w);result.push({k,removed:cases,availableEnough:possible,boards,first});if(boards)break;
 }
 return result;
}

const seed = BigInt(receipt.seed);
const width = receipt.width;
let reflection = 0n;
for (let i = 0; i < width; i++) {
  if (seed & (1n << BigInt(i))) reflection |= 1n << BigInt(width - i - 1);
}
const count = word => word.toString(2).split('1').length - 1;
assert.equal(count(seed), receipt.population);
assert.equal(String(reflection), receipt.reflection);
assert.equal(count(seed & ~reflection), receipt.replacementsToReflection);
let progressions = 0;
let contained = 0;
for (let d = 1; 3 * d < width; d++) {
  for (let a = 0; a + 3 * d < width; a++) {
    progressions++;
    if ([0, 1, 2, 3].every(k => (seed & (1n << BigInt(a + k * d))) !== 0n)) contained++;
  }
}
assert.equal(progressions, receipt.physicalProgressions);
assert.equal(contained, receipt.containedProgressions);
assert.equal(contained, 0);
assert.deepEqual(nearWitness(width, seed, 5), receipt.additionFirst);
assert.deepEqual(nearByDeletions(width, seed, 7), receipt.deletionFirst);
console.log(JSON.stringify({width, population: count(seed), verifiedReplacementRadius: 7}));
