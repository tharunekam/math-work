'use strict';
const {makeContext,population}=require('./opposite.cjs');
const {enumerateMode}=require('./enumerate.cjs');
const {speedWord,fastStats}=require('./fast-opposite.cjs');
const {independentTails}=require('./independent.cjs');

function suffixCapacity(tail) {
  const full=(1<<23)-1,fixed=tail<<23,cap=new Uint8Array(full+1);
  for(let mask=1;mask<=full;mask++){
    const all=mask|fixed;let hits=0;
    for(let d=1;3*d<28;d++){
      const starts=all&(all>>>d)&(all>>>(2*d))&(all>>>(3*d));
      if(starts){const bit=starts&-starts;hits=(bit|(bit<<d)|(bit<<(2*d))|(bit<<(3*d)))&full;break;}
    }
    if(!hits){cap[mask]=population(mask);continue;}
    let best=0;for(let u=hits;u;u&=u-1)best=Math.max(best,cap[mask^(u&-u)]);
    cap[mask]=best;
  }
  return cap;
}
function context95(R,capacity){
 const full=(1<<23)-1,tail=31^(1<<R),rules=[],singles=[],reject=[],blockFar=[];
 for(let d=1;3*d<95;d++)for(let a=0;a+3*d<95;a++){
   let l=0,h=0,e=0,f=0,ignored=false,onlyLeft=true;
   for(let j=0;j<4;j++){
     const q=a+j*d;
     if(q<22)l|=1<<q;else if(q<45)h|=1<<(q-22);
     else{onlyLeft=false;if(q<67)e|=1<<(q-45);else if(q<90)f|=1<<(q-67);
       else if(!(tail&(1<<(q-90))))ignored=true;}
   }
   if(ignored||onlyLeft)continue;
   const cnt=population(f);
   if(!e&&!f){reject.push([l,h]);continue;}
   if(!e&&cnt===1){blockFar.push([l,h,f]);continue;}
   if(cnt===4)continue;
   if(!f&&population(e)===1)singles.push([l,h,e]);
   rules.push([l,h,e,f,cnt]);
 }
 function baseFar(word){
   const lo=word%(1<<22),hi=Math.floor(word/(1<<22));let avail=full;
   for(const [l,h] of reject)if((l&lo)===l&&(h&hi)===h)return -1;
   for(const [l,h,f] of blockFar)if((l&lo)===l&&(h&hi)===h)avail&=~f;
   return avail;
 }
 return{full,capacity,farCapacity:suffixCapacity(tail),rules,singles,baseFar};
}
function fiveEngine(L,R){
 const tail=31^(1<<R),head=31^(1<<L);
 const source=makeContext(),ctx=context95(R,source.capacity);let words=[];
 const phys=independentTails(ctx,w=>{let rev=0n,y=w;for(let i=0;i<95;i++){rev=(rev<<1n)|(y&1n);y>>=1n;}words.push(String(rev<w?rev:w));},
   {width:95,nearStart:45,farStart:67,fixed:BigInt(tail)<<90n});
 return (a,e,p,k)=>{
   const stats=fastStats(),before=phys.result.physicalBoards;words=[];
   const generated=enumerateMode(e,a-e,p,k,w=>{
     if(w%32!==head)throw Error('prefix');speedWord(w,39-a,ctx,stats,undefined,phys.check);
   },head);
   return {L,R,a,e,p,k,first:generated.first,stop:generated.stop,eligible:generated.hits,near:stats.nearNodes,residual:stats.active,
     physical:phys.result.physicalBoards-before,boards:[...new Set(words)].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)};
 };
}
module.exports={fiveEngine,context95,suffixCapacity};
