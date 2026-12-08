"use strict";
const {fastEnumerateHalf} = require("../enumerate-free-halves.cjs");

function makeFastMatcher() {
  function masks(sites) {let lo=0,hi=0;for(const q of sites){if(q<32)lo|=1<<q;else hi|=1<<(q-32);}return [lo,hi];}
  const blocked=Array.from({length:21},(_,j)=>{const i=45+j,ret=[];
    for(let d=j+1;3*d<=i;d++)ret.push(masks([i-d,i-2*d,i-3*d]));
    return ret;
  });
  const paired=Array.from({length:21},()=>Array(21).fill(null));
  for(let j=0;j<21;j++)for(let k=j+1;k<21;k++){
    const d=k-j,i=45+j;
    if(i-d<45 && i-2*d>=0)paired[j][k]=masks([i-d,i-2*d]);
  }
  function pc(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;}
  function fits(m,required,adj) {
    if(required===0)return true;
    if(pc(m)<2*required)return false;
    const b=m&-m,j=31-Math.clz32(b),rest=m^b;
    let right=rest&adj[j];
    while(right){const p=right&-right;if(fits(rest^p,required-1,adj))return true;right^=p;}
    return fits(rest,required,adj);
  }
  const cuts=[[21,14],[19,15],[18,16],[16,17]];
  return function proof(word,goal){
    const lo=word|0,hi=Math.floor(word/2**32);
    let open=(1<<21)-1;
    for(let j=0;j<21;j++)for(const [l,h] of blocked[j])if((lo&l)===l && (hi&h)===h){open^=1<<j;break;}
    const options=[];
    for(const [w,tail] of cuts){const m=open&((1<<w)-1),size=pc(m),budget=goal-tail,need=size-budget;
      if(need<=0)return 0;
      if(size<=2*budget)options.push([m,need]);}
    if(!options.length)return -1;
    const adj=new Uint32Array(21);
    let bits=open;
    while(bits){const b=bits&-bits,j=31-Math.clz32(b);bits^=b;let zs=bits;
      while(zs){const t=zs&-zs,k=31-Math.clz32(t);zs^=t;const p=paired[j][k];
        if(p && (lo&p[0])===p[0] && (hi&p[1])===p[1]){adj[j]|=t;adj[k]|=b;}}}
    options.sort((a,b)=>a[1]-b[1]);
    for(const [m,need] of options)if(fits(m,need,adj))return need;
    return -1;
  }
}

module.exports = {makeFastMatcher};

if (require.main === module) {
  const capacities = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18,19,20,20,20,21,21,21,22,22,22,23,23,24];
  const check = makeFastMatcher();
  const results = [];
  for (const [rank,goal] of [[23,17],[22,18],[21,19]]) {
    const buckets = {};
    let uncovered=0;
    const traversal = fastEnumerateHalf(45,rank,capacities,word => {
      const needed = check(word,goal);
      if (needed < 0) uncovered++;
      else buckets[needed] = (buckets[needed] || 0) + 1;
    });
    results.push({rank,goal,seen:traversal.count,uncovered,buckets});
  }
  console.log(JSON.stringify(results,null,2));
}
