'use strict';
function physical(width, atom) {
  return Array.from({length:2**width},(_,x)=>{
    for(let word=atom,t=0;t<4;t++,word=Math.floor(word/3)){
      const d=word%3,driver=d===2?3:d;
      x=(x^((x<<1)|(x<<2)|driver))%2**width;
    }
    return x;
  });
}
const compose=(f,g)=>g.map(x=>f[x]);
function inverse(f){const g=[];f.forEach((x,j)=>{g[x]=j;});return g;}
function order(f){
  let ord=1;const seen=new Set;
  for(let i=0;i<f.length;i++)if(!seen.has(i)){
    let x=i,n=0;
    do{seen.add(x);x=f[x];n++;}while(x!==i);
    if(n&(n-1))throw Error('non-dyadic order');
    ord=Math.max(ord,n);
  }
  return ord;
}
function assemble(c){
  const w=c.width,n=2**w,id=Array.from({length:n},(_,i)=>i),entries=[];
  function evaluate(recipe){
    const has=Number.isInteger(recipe.input);
    let f=has?physical(w,recipe.input):id;
    let blocks=has?1n:0n,backBlocks=has?BigInt(order(f)===1?1:order(f)-1):0n;
    for(const token of (has?recipe.tail:recipe.word)){
      const e=entries[Math.abs(token)-1];if(!e||token===0)throw Error('missing previous generator');
      const positive=token>0;
      f=compose(positive?e.f:e.inv,f);
      blocks+=positive?e.blocks:e.backBlocks;backBlocks+=positive?e.backBlocks:e.blocks;
    }
    const o=BigInt(order(f));
    if(o>1n){
      if((o-1n)*backBlocks<blocks)blocks=(o-1n)*backBlocks;
      if((o-1n)*blocks<backBlocks)backBlocks=(o-1n)*blocks;
    }
    return{f,inv:inverse(f),blocks,backBlocks};
  }
  for(const r of c.recipes)entries.push(evaluate(r));
  return{entries,evaluate,id};
}
function findOdd(c){
  const {entries,evaluate,id}=assemble(c),w=c.width,levels=[];
  for(let j=0;j<id.length;j++){
    const gs=entries.map((e,i)=>[e,i+1]).filter(([e])=>id.slice(0,j).every(k=>e.f[k]===k));
    const queue=[j],table=new Map([[j,[]]]);
    for(let i=0;i<queue.length;i++){
      const x=queue[i];
      for(const [e,k] of gs){const y=e.f[x];if(!table.has(y)){table.set(y,table.get(x).concat(k));queue.push(y);}}
    }
    levels.push(table);
  }
  let best=null;
  for(let input=0;input<81;input++){
    let f=physical(w,input);const tail=[];
    for(let j=0;j<id.length;j++)if(f[j]!==j){
      const path=levels[j].get(f[j]);if(!path)throw Error('missing transversal');
      for(const k of [...path].reverse()){f=compose(entries[k-1].inv,f);tail.push(-k);}
    }
    const witness={input,tail},e=evaluate(witness);
    if(e.f.some((x,i)=>x!==i))throw Error('not an identity');
    if(e.blocks%2n&&(!best||e.blocks<BigInt(best.odd_blocks)))best={...witness,odd_blocks:e.blocks.toString()};
  }
  if(!best)throw Error('no odd identity in tested programs');
  let even=Infinity,evenAtom=null;
  for(let a=0;a<81;a++){const l=order(physical(w,a));if(l<even){even=l;evenAtom=a;}}
  const evenBlocks=even;
  let maxLength=0n;
  for(let j=0;j<id.length;j++){
    const steps=entries.filter(e=>id.slice(0,j).every(k=>e.f[k]===k)).flatMap(e=>[[e.f,e.blocks],[e.inv,e.backBlocks]]);
    const dist=new Map([[j,0n]]),used=new Set;
    for(;;){
      let x=null;
      for(const [v,d] of dist)if(!used.has(v)&&(x===null||d<dist.get(x)))x=v;
      if(x===null)break;used.add(x);
      for(const [f,len] of steps){const y=f[x],d=dist.get(x)+len;if(!dist.has(y)||d<dist.get(y))dist.set(y,d);}
    }
    if(dist.size!==c.orbit_sizes[j])throw Error('orbit/stabilizer disagreement');
    maxLength+=[...dist.values()].reduce((a,b)=>a>b?a:b,0n);
  }
  const threshold=maxLength+BigInt(evenBlocks-1)*(BigInt(best.odd_blocks)-1n);
  return{width:w,odd_identity:best,second_identity:{atom:evenAtom,repeat:evenBlocks},sufficient_generator_blocks:maxLength.toString(),sufficient_four_tick_blocks:threshold.toString()};
}
if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs'),cs=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
  console.log(JSON.stringify(cs.map(findOdd),null,2));
}
