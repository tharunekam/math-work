/** Complete geometric 22+19 replay. Its only data input is the original 45-site left catalogue. */
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
const bytes=readFileSync(new URL("../../../census/population22.u64le",import.meta.url));
if (createHash("sha256").update(bytes).digest("hex")!=="cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0") throw Error("Unexpected left catalogue");
const words=[];
for(let i=0;i<bytes.length;i+=8)words.push(Number(bytes.readBigUInt64LE(i)));

function stockCap20() {
 const bank=new Uint8Array(1<<20);
 for(let word=1;word<bank.length;word++) {
  let free=true;for(let d=1;3*d<20;d++)if(word&(word>>>d)&(word>>>(2*d))&(word>>>(3*d))){free=false;break;}
  if(free)bank[word]=bank[word&(word-1)]+1;
 }
 for(let bit=1;bit<bank.length;bit*=2)for(let start=0;start<bank.length;start+=2*bit)
   for(let j=start+bit;j<start+2*bit;j++)if(bank[j-bit]>bank[j])bank[j]=bank[j-bit];
 return bank;
}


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

function directTailCover(words) {
 const world=(1<<22)-1,full=(1<<23)-1,farBank=stockCap20(),packed=new Uint8Array(1<<23);
 const nearFree=new Uint8Array(1<<22),nearCount=new Uint8Array(1<<22);
 for(let s=1;s<=world;s++){nearCount[s]=nearCount[s>>>1]+(s&1);let ok=true;
  for(let d=1;3*d<22;d++)if(s&(s>>>d)&(s>>>(2*d))&(s>>>(3*d))){ok=false;break;}
  nearFree[s]=ok?1:0;}
 const parts=Array.from({length:21},(_,i)=>(1<<i)-1);
 function limit(mask){
  if(packed[mask])return packed[mask]-1;
  let m=14;
  for(let i=3;i<=20;i++)m=Math.min(m,farBank[mask&parts[i]]+farBank[mask>>>i]);
  for(const [a,b] of [[1,20],[2,20],[2,19]])m=Math.min(m,farBank[mask&parts[a]]+farBank[(mask>>>a)&parts[b]]+farBank[mask>>>(a+b)]);
  packed[mask]=m+1;return m;
 }
 const all=allCrossings(),single=all.filter(r=>r.farCount===1),multiple=all.filter(r=>r.farCount>=2),nearRows=[];
 const internal=[];
 for(let d=1;3*d<23;d++)for(let a=0;a+3*d<23;a++)
  internal.push((1<<a)|(1<<(a+d))|(1<<(a+2*d))|(1<<(a+3*d)));
 for(let d=1;3*d<67;d++)for(let a=0;a<45&&a+3*d<67;a++){
  let lo=0,hi=0,near=0,n=0;
  for(let j=0;j<4;j++){const i=a+j*d;if(i<32)lo|=1<<i;else if(i<45)hi|=1<<(i-32);else{near|=1<<(i-45);n++;}}
  if(n===2||n===3)nearRows.push({lo,hi,near});
 }
 const layers=Array.from({length:23},()=>({pairs:0,tiled:0,exceptions:0,tree_nodes:0,max_nodes:0,far_leaves:0,max_depth:0}));
 let uncovered=0,total=0;const survivors=[];
 for(let id=0;id<words.length;id++){
  const word=BigInt(words[id]),lo=words[id]|0,hi=Math.floor(words[id]/2**32);let forbid=0n;
  for(let d=1n;d<23n;d++)forbid|=(word<<d)&(word<<(2n*d))&(word<<(3n*d));
  const permitted=Number((~(forbid>>45n))&BigInt(world));
  if(nearCount[permitted]<5)continue;
  function applies(r){return (r.lo&lo)===r.lo&&(r.hi&hi)===r.hi&&(r.near&permitted)===r.near;}
  const near=nearRows.filter(applies).map(r=>r.near),one=single.filter(applies);let rest;
  for(let points=permitted;points;points=(points-1)&permitted) {
   const k=nearCount[points];if(k<5||!nearFree[points]||near.some(m=>(m&points)===m))continue;
   const stats=layers[k];stats.pairs++;total++;
   let far=full;for(const r of one)if((r.near&points)===r.near)far&=~r.far;
   const goal=19-k;if(limit(far)<goal){stats.tiled++;continue;}
   stats.exceptions++;
   if(!rest)rest=multiple.filter(applies);
   const edges=rest.filter(r=>(r.near&points)===r.near&&(r.far&far)===r.far)
    .sort((a,b)=>a.farCount-b.farCount||a.far-b.far).map(r=>r.far);
   for(const e of internal)if((far&e)===e)edges.push(e);
   let visits=0;
   function close(mask,depth) {
    visits++;stats.max_depth=Math.max(stats.max_depth,depth);
    if(limit(mask)<goal){stats.far_leaves++;return true;}
    const q=edges.find(e=>(e&mask)===e);if(q===undefined)return false;
    for(let v=q;v;){const b=v&-v;v^=b;if(!close(mask^b,depth+1))return false;}
    return true;
   }
   if(!close(far,0)){uncovered++;if(survivors.length<10)survivors.push([id,points]);}
   stats.tree_nodes+=visits;stats.max_nodes=Math.max(stats.max_nodes,visits);
  }
 }
 return {physical_lefts:words.length,physical_near_pairs:total,rules_in_far:all.length,conditional_on_right_bdd:false,uncovered,survivors,
   by_near_size:Object.fromEntries(layers.map((s,i)=>[i,s]).filter(([i,s])=>s.pairs))};
}
const result=directTailCover(words);
if (result.physical_lefts!==265779 || result.physical_near_pairs!==10235608 || result.uncovered!==0) throw Error("Incomplete coverage");
console.log(JSON.stringify(result,null,2));
