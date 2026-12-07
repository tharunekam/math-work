import {population32} from '../../../frontier.mjs';
/** Exact capacity upper bounds on masked contiguous blocks of width at most 20. */
export function capacities20(){
  const table=new Uint8Array(1<<20);
  for(let w=1;w<table.length;w++){
    let d=1,hits=0;
    for(;3*d<20;d++){hits=w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d));if(hits)break;}
    if(!hits){table[w]=table[w&(w-1)]+1;continue;}
    const bit=hits&-hits;
    table[w]=Math.max(table[w^bit],table[w^(bit<<d)],table[w^(bit<<(2*d))],table[w^(bit<<(3*d))]);
  }
  return table;
}

export function farForests(cores,need,cap){
 const full=2**23-1,cache=new Uint8Array(1<<23),partitionId=new Uint8Array(1<<23),parts=[];
 for(let j=3;j<=20;j++)parts.push([j,23-j]);parts.push([1,20,2],[2,20,1],[2,19,2]);
 const physical=[];for(let d=1;d<=14;d++)for(let a=0;a+3*d<45;a++){
  let n=0,f=0;for(let i=0;i<4;i++){const s=a+i*d;if(s<22)n|=1<<s;else f|=1<<(s-22);}if(f)physical.push([n,f]);}
 function partition(x){
  if(cache[x])return cache[x]-1;
  let best=30,bid=0;
  for(let j=0;j<parts.length;j++){let z=x,c=0;for(const k of parts[j]){c+=cap[z&((1<<k)-1)];z>>>=k;}if(c<best){best=c;bid=j;}}
  cache[x]=best+1;partitionId[x]=bid;return best;
 }
 const bytes=[],roots=[];let leaves=0,maxNodes=0,staticCases=0,maxDepth=0;
 for(const row of cores){const c=row[0],active=[...new Set(physical.filter(e=>(e[0]&c)===e[0]).map(e=>e[1]))];
  let unary=0;for(const e of active)if(!(e&(e-1)))unary|=e;
  let start=bytes.length;
  function visit(live,on,edges,depth){
   maxDepth=Math.max(maxDepth,depth);
   if(partition(live)<need){leaves++;bytes.push(23+partitionId[live]);return;}
   const bans=new Int32Array(23);
   for(const e of edges){const rest=e&~on;if(population32(rest)!==2)continue;
    const a=rest&-rest,b=rest^a;bans[31-Math.clz32(a)]|=b;bans[31-Math.clz32(b)]|=a;}
   let best=1e9,chosen=0;
   for(let r=live&~on;r;r&=r-1){const bit=r&-r,i=31-Math.clz32(bit),y=partition(live&~bans[i]),n=partition(live^bit);
    const score=1000*(Math.max(n-need+1,0)+Math.max(y-need+1,0))+20*Math.max(y,n)-population32(bans[i]);
    if(score<best){best=score;chosen=bit;}}
   if(!chosen)throw Error('genuine right witness');
   const i=31-Math.clz32(chosen),next=live&~bans[i];
   bytes.push(i);visit(live^chosen,on,edges.filter(e=>!(e&chosen)),depth+1);visit(next,on|chosen,edges.filter(e=>!(e&~next)),depth+1);
  }
  visit(full&~unary,0,active.filter(e=>!(e&unary)),0);const size=bytes.length-start;roots.push(size);maxNodes=Math.max(maxNodes,size);if(size===1)staticCases++;
 }
 return {cores:cores.length,need,nodes:bytes.length,leaves,maxNodes,maxDepth,staticCases,bits:Uint8Array.from(bytes).toBase64(),roots,parts};
}


export function verifyFarForest(cores,need,bytes,parts,cap){
 let v=0,nodes=0,leaves=0,worst=0;const full=(1<<23)-1;
 function available(c,on,off){
  let no=off;
  const lo=c|(on<<22),hi=on>>>10;
  function at(p){if(p>=64||p<=-32)return 0;if(p>=32)return hi>>>(p-32);if(p>0)return (lo>>>p)|(hi<<(32-p));if(p<0)return lo<<-p;return lo;}
  for(let d=1;d<=14;d++){
   const a=at(22-d),b=at(22-2*d),f=at(22+d),g=at(22+2*d);
   no|=(a&b&at(22-3*d))|(a&b&f)|(a&f&g)|(f&g&at(22+3*d));
  }
  return full&~no;
 }
 for(const [c] of cores){const start=nodes;
  function visit(on,off){
   if(v>=bytes.length)throw Error('unexpected end');
   nodes++;const tag=bytes[v++];if(tag<23){const bit=1<<tag;if((on|off)&bit)throw Error('repeated site');visit(on,off|bit);visit(on|bit,off);return;}
   const split=parts[tag-23];if(!split||split.some(k=>k<1||k>20)||split.reduce((a,b)=>a+b,0)!==23)throw Error('invalid split');
   leaves++;let x=available(c,on,off),cost=0;for(const k of split){cost+=cap[x&((1<<k)-1)];x>>>=k;}if(cost>=need)throw Error('false physical cutoff');
  }
  visit(0,0);worst=Math.max(worst,nodes-start);
 }
 if(v!==bytes.length)throw Error('trailing roots');
 return {cores:cores.length,need,nodes,leaves,maxNodes:worst};
}
