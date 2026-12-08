"use strict";
function covers(big,small){const h=Math.floor(small/2**32),l=small|0;return ((big|0)&l)===l&&(Math.floor(big/2**32)&h)===h;}
function selectCatalogue(original,cores) {
  const base=new Map(original);
  const cost=encoded=>130+Math.ceil(encoded.length*1.807);
  const sets=new Map(cores);
  for(const [word,buf] of sets)if(base.has(word)&&buf.length<base.get(word).length)base.set(word,buf);
  const words=[...base.keys()].sort((a,b)=>a-b),prices=words.map(w=>cost(base.get(w)));
  const candidates=[];
  for(const [core,encoded] of sets){
    if(base.has(core))continue;
    const support=[];for(let i=0;i<words.length;i++)if(covers(words[i],core))support.push(i);
    const fixed=cost(encoded);
    if(support.reduce((v,j)=>v+prices[j],0)>fixed)candidates.push({core,encoded,cost:fixed,support});
  }
  function improve(mode){
    const active=new Set(),counts=new Uint16Array(words.length);
    function add(id){active.add(id);for(const j of candidates[id].support)counts[j]++;}
    function erase(id){active.delete(id);for(const j of candidates[id].support)counts[j]--;}
    for(;;){
      let winner=-1,best=0;
      for(let i=0;i<candidates.length;i++)if(!active.has(i)){
        const c=candidates[i],unpaid=c.support.reduce((v,j)=>v+(counts[j]===0?prices[j]:0),0);
        const net=unpaid-c.cost;
        const priority=mode===0?net:mode===1?net/c.cost:net/Math.sqrt(c.cost);
        if(priority>best){best=priority;winner=i;}
      }
      if(winner>=0){add(winner);continue;}
      let saved=0,remove=-1;
      for(const i of active){
        const c=candidates[i],exposed=c.support.reduce((v,j)=>v+(counts[j]===1?prices[j]:0),0);
        if(c.cost-exposed>saved){saved=c.cost-exposed;remove=i;}
      }
      if(remove>=0){erase(remove);continue;}
      break;
    }
    const byWord=new Map(),proofs=new Map();
    for(const i of active){
      const c=candidates[i];proofs.set(c.core,c.encoded);
      for(const j of c.support)if(!byWord.has(words[j]))byWord.set(words[j],c.core);
    }
    for(const w of words)if(!byWord.has(w)){byWord.set(w,w);proofs.set(w,base.get(w));}
    const price=[...proofs.values()].reduce((v,p)=>v+cost(p),0);
    return {price,proofs:[...proofs].sort((a,b)=>a[0]-b[0]),byWord:[...byWord].sort((a,b)=>a[0]-b[0]),
      general:active.size,inherited:words.filter(w=>w!==byWord.get(w)).length};
  }
  const attempts=[0,1,2].map(improve).sort((a,b)=>a.price-b.price);
  const best=attempts[0],map=new Map(best.proofs);
  for(const [w,c] of best.byWord)if(!covers(w,c)||!map.has(c))throw Error("unsupported sparse assignment");
  return {...best,compared_prices:attempts.map(a=>a.price),original_price:prices.reduce((a,b)=>a+b,0),
    possibilities:candidates.length};
}
module.exports={selectCatalogue,covers};