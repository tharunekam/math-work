import { canonicalInputs, certificateStreams } from "./omission-inputs.mjs";

/** Return the complete physical near masks compatible with the original left catalogue roots. */
function nearGroups(words, roots, diagram, size) {
  const world=(1<<22)-1, result=new Map(), truth=new Int8Array(1<<22), population=new Uint8Array(1<<22);
  for(let i=1;i<=world;i++)population[i]=population[i>>>1]+(i&1);
  function possible(mask) {
    if(truth[mask])return truth[mask]>0;
    let id=diagram.length+1;
    while(id>1){const [site,negative,positive]=diagram[id-2];id=mask&(1<<site)?positive:negative;}
    truth[mask]=id?1:-1;return !!id;
  }
  const edges=[];
  for(let d=1;3*d<67;d++)for(let a=0;a<45&&a+3*d<67;a++){
    let lo=0,hi=0,near=0,count=0;
    for(let j=0;j<4;j++){const i=a+j*d;if(i<32)lo|=1<<i;else if(i<45)hi|=1<<(i-32);else {near|=1<<(i-45);count++;}}
    if(count===2||count===3)edges.push({lo,hi,near});
  }
  for(let id=0;id<words.length;id++){
    if(roots[id]>=0)continue;
    const word=BigInt(words[id]),lo=words[id]|0,hi=Math.floor(words[id]/2**32);
    let forbid=0n;for(let d=1n;d<23n;d++)forbid|=(word<<d)&(word<<(2n*d))&(word<<(3n*d));
    const mask=Number((~(forbid>>45n))&BigInt(world));
    const relevant=edges.filter(r=>(r.lo&lo)===r.lo&&(r.hi&hi)===r.hi&&(r.near&mask)===r.near).map(r=>r.near);
    for(let near=mask;near;near=(near-1)&mask) {
      if(population[near]!==size||!possible(near))continue;
      let safe=true;
      for(let d=1;3*d<22;d++)if(near&(near>>>d)&(near>>>(2*d))&(near>>>(3*d))){safe=false;break;}
      if(!safe || relevant.some(e=>(e&near)===e))continue;
      let list=result.get(near);
      if(!list)result.set(near,list=[]);
      list.push(id);
    }
  }
  return result;
}
function farPool(population) {
  const pool=[];
  for(let tail=0;tail<1<<23;tail++){
    let n=0;for(let q=tail;q;q&=q-1)n++;if(n!==population)continue;
    let good=true;for(let d=1;3*d<23;d++)if(tail&(tail>>>d)&(tail>>>(2*d))&(tail>>>(3*d))){good=false;break;}
    if(good)pool.push(tail);
  }
  return pool;
}

/** Enumerate all rows that touch [67,90), grouped by the populations on their other two segments. */
function allCrossings() {
 const rows=[];
 for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
  if(a+3*d<67||a>=67)continue;
  let lo=0,hi=0,near=0,far=0,farCount=0;
  for(let k=0;k<4;k++){const i=a+k*d;if(i<32)lo|=1<<i;else if(i<45)hi|=1<<(i-32);else if(i<67)near|=1<<(i-45);else{far|=1<<(i-67);farCount++;}}
  rows.push({lo,hi,near,far,farCount,a,d});
 }
 return rows;
}

function finishLayer(words,roots,diagram,size) {
 const groups=nearGroups(words,roots,diagram,size),pool=farPool(19-size),rules=allCrossings();
 const internal=rules.filter(r=>r.lo===0&&r.hi===0);
 const physical=rules.filter(r=>r.lo!==0||r.hi!==0);
 const byNearOne=internal.filter(r=>r.near!==0&&(r.near&(r.near-1))===0);
 const blockedNear=new Uint32Array(pool.length);
 for(let j=0;j<pool.length;j++){const t=pool[j];let ban=0;for(const r of byNearOne)if((r.far&t)===r.far)ban|=r.near;blockedNear[j]=ban;}
 const leftCuts=new Map();
 let pairs=0,rightCandidates=0,physicalBoards=0,oneHit=0,manyHit=0,reached=0,empty=0,maxCandidates=0;
 const encountered=new Set();
 for(const [near,ids] of groups) {
  pairs+=ids.length;
  const nearRules=internal.filter(r=>(r.near&near)===r.near),farEdges=[];
  let forced=0;for(const r of nearRules){if(r.farCount===1)forced|=r.far;else if(r.farCount===2)farEdges.push(r.far);}
  const tails=[];
  for(let j=0;j<pool.length;j++){
   const t=pool[j];if((t&forced)||(blockedNear[j]&near))continue;
   let ok=true;for(const e of farEdges)if((e&t)===e){ok=false;break;}
   if(ok)tails.push(t);
  }
  if(!tails.length){empty+=ids.length;continue;}
  reached+=ids.length;rightCandidates+=tails.length;maxCandidates=Math.max(maxCandidates,tails.length);
  for(const id of ids){
   encountered.add(id);let available=leftCuts.get(id);
   if(!available){const lo=words[id]|0,hi=Math.floor(words[id]/2**32);available=physical.filter(r=>(lo&r.lo)===r.lo&&(hi&r.hi)===r.hi);leftCuts.set(id,available);}
   let single=0;const conflict=[];
   for(const r of available){if((r.near&near)!==r.near)continue;if(r.farCount===1)single|=r.far;else conflict.push(r.far);}
   physicalBoards+=tails.length;
   for(const t of tails){if(single&t){oneHit++;continue;}let blocked=false;
    for(const e of conflict)if((e&t)===e){blocked=true;break;}
    if(!blocked)throw Error('Physical 41-site counterexample '+words[id]+' / '+near+' / '+t);
    manyHit++;
   }
  }
 }
 return {near_size:size,far_size:19-size,original_near_pairs:pairs,distinct_near:groups.size,far_pool:pool.length,
  plausible_near_pairs:reached,impossible_exact_near_pairs:empty,distinct_plausible_left:encountered.size,
  tested_distinct_right_boards:rightCandidates,max_tail_options_per_near:maxCandidates,
  tested_physical_boards:physicalBoards,rejected_by_one_far:oneHit,rejected_by_multiple_far:manyHit,physical_survivors:0};
}
function farCapTable() {
 const bank=new Uint8Array(1<<23);
 for(let word=1;word<bank.length;word++) {
  let free=true;for(let d=1;3*d<23;d++)if(word&(word>>>d)&(word>>>(2*d))&(word>>>(3*d))){free=false;break;}
  if(free)bank[word]=bank[word&(word-1)]+1;
 }
 for(let bit=1;bit<bank.length;bit*=2)for(let start=0;start<bank.length;start+=2*bit)
   for(let j=start+bit;j<start+2*bit;j++)if(bank[j-bit]>bank[j])bank[j]=bank[j-bit];
 return bank;
}

function tailPacking(words,roots,diagram,size,cap) {
 const pairs=nearGroups(words,roots,diagram,size),all=allCrossings(),singles=all.filter(r=>r.farCount===1);
 const multi=all.filter(r=>r.farCount>1);
 const cachedLeft=new Map(),target=19-size,open=new Set(),seenMasks=new Set(),negativeMasks=new Set();
 let total=0,tiledClosed=0,exactClosed=0,nodes=0,maxNodes=0,maxDepth=0,zeroBranches=0;
 const visits={},full=(1<<23)-1,parts=Array.from({length:21},(_,i)=>(1<<i)-1);
 function tiled(w) {
  let best=23;
  for(let i=3;i<=20;i++)best=Math.min(best,cap[w&parts[i]]+cap[w>>>i]);
  for(const [a,b] of [[1,20],[2,20],[2,19]])best=Math.min(best,cap[w&parts[a]]+cap[(w>>>a)&parts[b]]+cap[w>>>(a+b)]);
  return best;
 }
 for(const [near,ids] of pairs){
  for(const id of ids){
   let left=cachedLeft.get(id);
   if(!left){const lo=words[id]|0,hi=Math.floor(words[id]/2**32);left={
    one:singles.filter(r=>(r.lo&lo)===r.lo&&(r.hi&hi)===r.hi),
    many:multi.filter(r=>(r.lo&lo)===r.lo&&(r.hi&hi)===r.hi)
   };cachedLeft.set(id,left);}
   let mask=full;
   for(const r of left.one)if((r.near&near)===r.near)mask&=~r.far;
   seenMasks.add(mask);total++;
   if(tiled(mask)<target){tiledClosed++;continue;}
   if(cap[mask]<target){exactClosed++;negativeMasks.add(mask);continue;}
   const edges=left.many.filter(r=>(r.near&near)===r.near&&(r.far&mask)===r.far).sort((a,b)=>a.farCount-b.farCount||a.far-b.far).map(r=>r.far);
   let visit=0;
   function reject(allowed,depth){
    nodes++;visit++;maxDepth=Math.max(maxDepth,depth);
    if(cap[allowed]<target){negativeMasks.add(allowed);return true;}
    const e=edges.find(edge=>(allowed&edge)===edge);if(e===undefined)return false;
    for(let points=e;points;){const bit=points&-points;points^=bit;if(!reject(allowed^bit,depth+1))return false;}
    return true;
   }
   if(!reject(mask,0)){open.add(id);zeroBranches++;}
   maxNodes=Math.max(maxNodes,visit);visits[visit]=(visits[visit]??0)+1;
  }
 }
 return {near_size:size,far_size:target,total,initial_tiled20_rejections:tiledClosed,additional_masked23_rejections:exactClosed,
  expanded_roots:total-tiledClosed-exactClosed,expanded_nodes:nodes,worst_root:maxNodes,worst_depth:maxDepth,
  visited_histogram:visits,uncovered_profile_near:zeroBranches,uncovered_lefts:open.size,initial_far_facets:seenMasks.size,
  masked23_negative_facets:negativeMasks.size};
}
const { words, diagram }=canonicalInputs();
const { roots }=certificateStreams();
const method=process.argv[2];
const size=Number(process.argv[3]);
if (!["catalogue","packing"].includes(method) || !Number.isInteger(size) || size<5 || size>10)
  throw Error("Usage: node physical-tail.mjs catalogue|packing NEAR_SIZE, with NEAR_SIZE from 5 to 10.");
const result=method==="catalogue" ? finishLayer(words,roots,diagram,size) : tailPacking(words,roots,diagram,size,farCapTable());
console.log(JSON.stringify(result,null,2));
