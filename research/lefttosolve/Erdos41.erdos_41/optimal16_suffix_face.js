'use strict';

function positiveFace(seed,target,p,q){
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  let levels=Array(target-seed.length+1).fill(0),rows=[],strict=0;
  function data(r){let pair=[],tri=0n;for(let i=0;i<r.length;i++)for(let j=i;j<r.length;j++){pair.push(r[i]+r[j]);for(let k=j;k<r.length;k++){const bit=1n<<BigInt(r[i]+r[j]+r[k]);if(tri&bit)throw Error('bad seed');tri|=bit;}}return [pair,tri];}
  function visit(r,pairs,T){
    let k=r.length;levels[k-seed.length]++;
    if(k===target){let attained=r.some((v,i)=>v*q===p*(i+1)**3);if(!attained)strict++;rows.push(r.slice());return;}
    let lo=r[k-1]+1,hi=Math.floor((k+1)**3*p/q);
    if(lo>hi)return;
    let blocked=0n;
    for(const z of pairs)blocked|=T>>BigInt(z+lo);
    let word=(~blocked)&((1n<<BigInt(hi-lo+1))-1n),base=lo;
    while(word){
      let chunk=Number(word&0xffffffffn)>>>0;
      while(chunk){
        let z=chunk&-chunk; const x=base+31-Math.clz32(z);chunk=(chunk&(chunk-1))>>>0;
        if(r.some(a=>((T>>BigInt(2*x+a))&1n)===1n))continue;
        r.push(x);
        if(k+1===target)visit(r,[],0n);
        else {
          let T2=T|(1n<<BigInt(3*x));
          for(const v of pairs)T2|=1n<<BigInt(x+v);
          for(let i=0;i<k;i++)T2|=1n<<BigInt(2*x+r[i]);
          visit(r,pairs.concat(r.map(a=>x+a)),T2);
        }
        r.pop();
      }
      base+=32;word>>=32n;
    }
  }
  const [pairs,T]=data(seed);visit(seed.slice(),pairs,T);
  for(const r of rows){const check=data(r);if(!check[1])throw Error('empty ledger');}
  const d=gcd(p,q);
  return {target,price:[p/d,q/d],level_nodes:levels,nodes:levels.reduce((a,b)=>a+b,0),strictly_better:strict,rows};
}

const seed = [0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714];
const prices = [[17,4858,4913],[18,5116,4913],[19,7318,6859],[20,8050,6859],[21,8362,6859],[22,10205,8000],[23,15939,12167],[24,16493,12167],[25,13069,9261],[26,25611,17576]];
if (typeof module !== 'undefined' && require.main === module) {
  const rank = Number(process.argv[2]);
  const price = prices.find(([n]) => n === rank);
  if (!price) throw Error('Expected a rank from 17 to 26');
  const t = Date.now();
  const result = positiveFace(seed, ...price);
  console.log(JSON.stringify({...result, elapsed_ms: Date.now()-t}));
}
