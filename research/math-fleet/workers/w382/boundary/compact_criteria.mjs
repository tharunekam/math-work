import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
const read = x => JSON.parse(readFileSync(new URL(x, import.meta.url)));
function compactIntervals(caps,limit){
 const all=[];
 const mask=w=>2**w-1;
 for(let cut=0;cut<=22;cut++){
   const budget=limit-caps[45-cut];if(budget<0)continue;
   all.push({mask:mask(cut),budget,cut,start:0,width:0});
   for(let width=4;width<=cut;width++){
     const price=caps[width];if(price>budget||price===width)continue;
     for(let start=0;start+width<=cut;start++){
       all.push({mask:mask(cut)^((mask(width)<<start)),budget:budget-price,cut,start,width});
     }
   }
 }
 function pop(w){let n=0;for(;w;w&=w-1)n++;return n;}
 const unique=all.filter((row,i)=>all.findIndex(x=>x.mask===row.mask&&x.budget===row.budget)===i);
 function implies(a,b){return Math.min(a.budget,pop(a.mask&b.mask))+pop(b.mask&~a.mask)<=b.budget;}
 const minimal=unique.filter((a,i)=>!unique.some((b,j)=>i!==j&&implies(a,b)&&(!implies(b,a)||j<i)));
 return {limit,all:all.length,minimal};
}
function prefixPrices(caps) {
  const prefixes=[new Uint8Array([0])];
  let tails=new Uint8Array([caps[45]]);
  for(let width=1;width<=22;width++){
    const half=2**(width-1),p=new Uint8Array(2*half),t=new Uint8Array(2*half);
    for(let mask=0;mask<t.length;mask++){
      let value=prefixes[width-1][mask&(half-1)]+Number(mask>=half);
      for(let length=2;length<=width;length++){
        const prior=width-length;
        value=Math.min(value,prefixes[prior][mask&((1<<prior)-1)]+caps[length]);
      }
      p[mask]=value;
      t[mask]=Math.min(tails[mask&(half-1)],value+caps[45-width]);
    }
    prefixes.push(p);tails=t;
  }
  return tails;
}


const caps=read('../census/maxima-through-45.json').caps,prices=prefixPrices(caps);
const counts=new Uint8Array(prices.length);
for(let m=1;m<counts.length;m++)counts[m]=counts[m&(m-1)]+1;
const reference=read('compact-criteria.json');
for(const limit of [18,19]){
  const tests=compactIntervals(caps,limit).minimal;
  const total=new Uint32Array(tests.length),unique=new Uint32Array(tests.length);
  const bits=Buffer.alloc(prices.length/8);
  let accepted=0,maximal=0;
  for(let mask=0;mask<prices.length;mask++){
    let n=0,last=-1;
    for(const [i,r] of tests.entries()){
      if(counts[mask&r.mask]<=r.budget){n++;last=i;total[i]++;}
    }
    assert.equal(n>0,prices[mask]<=limit);
    if(!n)continue;
    accepted++;bits[mask>>>3]|=1<<(mask&7);
    if(n===1)unique[last]++;
    let addable=false;
    for(let fresh=(prices.length-1)^mask;fresh;fresh&=fresh-1){
      if(prices[mask|(fresh&-fresh)]<=limit){addable=true;break;}
    }
    if(!addable)maximal++;
  }
  const actual={limit,early_sites:22,masks:prices.length,accepted,
    pattern_sha256:createHash('sha256').update(bits).digest('hex'),maximal_availabilities:maximal,
    tests:tests.map((r,k)=>({...r,count:total[k],exclusively:unique[k]}))};
  assert.deepEqual(actual,reference[limit]);
  console.log(JSON.stringify({limit,accepted,maximal,tests:tests.length,sha256:actual.pattern_sha256}));
}
