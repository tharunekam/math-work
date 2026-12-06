"use strict";

const {makeRoughIndex}=require("./rough_rank_index.cjs");

// The split at prime p_{a+1} produces the bounded queries for row a. Earlier
// factors are encoded in the sign and magnitude of their squarefree product.
function queriesForRank(target, chosen, index) {
  const products=new Int32Array(target.z+2);
  products[0]=1;
  let used=1;
  const queries=new Map(), prime=index.primes[chosen-1];
  for(let a=target.a; a>chosen; a--) {
    const p=index.primes[a-1], count=used;
    for(let i=0;i<count;i++) {
      const signed=products[i], d=Math.abs(signed)*p, sign=signed>0?-1:1;
      const n=Math.floor(target.x/d);
      if(n>target.z) {
        if(d>target.z || used===products.length) throw Error("Product bound violated");
        products[used++]=sign*d;
      } else if(a===chosen+1 && n>=(prime+1)*(prime+1)) {
        // All even numbers fail the p=2 filter on these rows.
        const stop=Math.floor((n+1)/2);
        queries.set(stop,(queries.get(stop)??0)+sign);
      }
    }
  }
  return queries;
}

function pop32(n) {
  n -= (n>>>1)&0x55555555;
  n = (n&0x33333333)+((n>>>2)&0x33333333);
  n = (n+(n>>>4))&0x0f0f0f0f;
  return Math.imul(n,0x01010101)>>>24;
}

function checkRow(target,chosen,blockSize=65504) {
  if(blockSize%32!==0 || blockSize>524286) throw Error("Invalid block geometry");
  const index=makeRoughIndex(target.z), queries=queriesForRank(target,chosen,index);
  const count=Math.floor((target.z+1)/2);
  const stopWeight=new Int32Array(count+1);
  let running=0, direct=0, distinct=0;
  for(const [stop,c] of queries) if(c) {
    distinct++; running+=c; stopWeight[stop]+=c;
    direct+=c*index.rough(2*stop-1,chosen);
  }
  const survives=new Uint8Array(count).fill(1);
  for(const p of index.primes.slice(1,chosen))
    for(let i=(p-1)/2;i<count;i+=p) survives[i]=0;

  let sum=0, maxWeight=0, intersections=0;
  const blocks=[];
  for(let base=0;base<count;base+=blockSize) {
    const n=Math.min(count-base,blockSize), words=Math.ceil(n/32);
    const mask=new Uint32Array(words), planes=[[],[]];
    let rowValue=0;
    for(let j=0;j<n;j++) {
      const position=base+j, word=j>>>5,bit=1<<(j&31);
      if(survives[position]) {mask[word]|=bit; rowValue+=running;}
      const s=running<0?1:0;
      let bits=Math.abs(running);
      maxWeight=Math.max(maxWeight,bits);
      while(bits!==0) {
        const plane=31-Math.clz32(bits&-bits);
        if(!planes[s][plane]) planes[s][plane]=new Uint32Array(words);
        planes[s][plane][word]|=bit;
        bits=(bits&(bits-1))>>>0;
      }
      running-=stopWeight[position+1];
    }
    const contributions=[];
    let verified=0;
    for(const [sign,set] of planes.entries()) for(const [j,plane] of set.entries()) {
      if(!plane) continue;
      let bits=0;
      for(let w=0;w<words;w++) bits+=pop32(mask[w]&plane[w]);
      const weight=(sign?-1:1)*2**j;
      contributions.push([weight,bits]); verified+=weight*bits;
    }
    if(verified!==rowValue) throw Error("Block intersection differs from the pointwise sum");
    intersections+=contributions.length; sum+=verified;
    blocks.push({base,odd_positions:n,contributions,weighted_sum:verified});
  }
  if(running!==0 || direct!==sum) throw Error("Weighted masks disagree with direct rank queries");
  return {x:target.x,rank:chosen,prime:index.primes[chosen-1],block_size:blockSize,odd_positions:count,
          nonzero_odd_prefix_queries:distinct,intersections,max_weight:maxWeight,weighted_sum:sum,blocks};
}
// Emit one literal challenge used by the Lean algebra proof. Offsets in the
// challenge are zero based among odd numbers 2*(base+j)+1.
function extractBlock(target,chosen,base,length) {
  const index=makeRoughIndex(target.z), queries=queriesForRank(target,chosen,index);
  const stops=new Int32Array(length+1);
  let total=0;
  for(const [k,c] of queries) if(k>base) {
    total+=c;
    if(k<=base+length) stops[k-base]+=c;
  }
  const masks=[[],[]],weights=[], primes=index.primes.slice(0,chosen);
  let survivorMask=0n,weightedSum=0;
  for(let j=0;j<length;j++) {
    const v=2*(base+j)+1, bit=1n<<BigInt(j);
    if(primes.every(p=>v%p!==0)) {
      survivorMask|=bit; weightedSum+=total;
    }
    let m=Math.abs(total),sign=Number(total<0);
    while(m) {
      const i=31-Math.clz32(m&-m);
      masks[sign][i]=(masks[sign][i]??0n)|bit;
      m=(m&(m-1))>>>0;
    }
    weights.push(total);
    total-=stops[j+1];
  }
  const planes=[];
  for(const [s,side] of masks.entries()) for(const [j,mask] of side.entries())
    if(mask) planes.push([(s?-1:1)*2**j,"0x"+mask.toString(16)]);
  return {x:target.x,rank:chosen,prime:primes.at(-1),base,length,weights,
    survivor_mask:"0x"+survivorMask.toString(16),planes,weighted_sum:weightedSum};
}
module.exports={checkRow,extractBlock};
if(require.main===module) {
  const fs=require("node:fs");
  const [spec,which,rank]=process.argv.slice(2);
  const target=JSON.parse(fs.readFileSync(spec,"utf8"))[Number(which)];
  console.log(JSON.stringify(checkRow(target,Number(rank))));
}
