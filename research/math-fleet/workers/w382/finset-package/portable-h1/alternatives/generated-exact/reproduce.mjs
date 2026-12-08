/** Rebuild the 23-site kernel bank, the seven physical left ranks, and each three-cut continuation. */
import {incremental} from "../../../portable-h2/diagnostic/incremental.mjs";
const room=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13];
function popcount(x){let n=0;for(;x;x&=x-1)n++;return n;}
function tailPool(k) {
  const words=[];
  for(let w=0;w<2**23;w++){
    if(popcount(w)!==k)continue;
    let free=true;
    for(let d=1;3*d<23;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){free=false;break;}
    if(free)words.push(w);
  }
  return words;
}
function generateRank(k,output,population=21) {
  const words=tailPool(k),len=words.length,goal=population-k;
  const buckets=Array.from({length:23},()=>new Uint32Array(Math.ceil(len/32)));
  for(let i=0;i<len;i++){
    let x=words[i];
    while(x){const bit=x&-x;buckets[31-Math.clz32(bit)][i>>>5]|=1<<(i&31);x^=bit;}
  }
  function int(a){let s='';for(let j=a.length-1;j>=0;j--)s+=a[j].toString(16).padStart(8,'0');return BigInt('0x'+(s||'0'));}
  const columns=buckets.map(int),all=(1n<<BigInt(len))-1n;
  const crossing=Array.from({length:22},()=>[]),internal=Array.from({length:22},()=>[]);
  for(let d=1;3*d<45;d++)for(let a=0;a<22&&a+3*d<45;a++){
    const row=[a,a+d,a+2*d,a+3*d];
    if(row[3]<22)internal[row[1]].push([2**row[1]+2**row[2]+2**row[3],2**a]);
    else{let required=0,bad=all;for(const p of row){if(p<22)required|=1<<p;else bad&=columns[p-22];}if(bad)crossing[a].push([required,bad]);}
  }
  const stats={population,tail_population:k,left_demand:goal,original_tail_masks:len,states:0,empty:0,rank:0,
    completed_left:0,nonempty_left:0,physical_words:0,cross_updates:0,maximum_tail_options:0};
  function visit(n,left,banned,need,candidates) {
    stats.states++;
    if(!candidates){stats.empty++;return;}
    if(need===0){
      stats.completed_left++;
      const hex=candidates.toString(16);
      let found=0;
      for(let end=hex.length;end>0;end-=8){
        const begin=Math.max(0,end-8),first=(hex.length-end)*4;
        let chunk=parseInt(hex.slice(begin,end),16)>>>0;
        while(chunk){
          const bit=chunk&-chunk;
          chunk^=bit;
          const rank=first+31-Math.clz32(bit);
          output.push(left+2**22*words[rank]);found++;
        }
      }
      stats.nonempty_left++;
      stats.physical_words+=found;
      stats.maximum_tail_options=Math.max(stats.maximum_tail_options,found);
      return;
    }
    if(Math.min(room[n],popcount(((2**n)-1)&~banned))<need){stats.rank++;return;}
    const j=n-1;
    visit(j,left,banned,need,candidates);
    if(!(banned&(1<<j))){
      const next=left|(1<<j);let blocked=banned,survive=candidates;
      for(const [req,bad] of crossing[j])if((next&req)===req){stats.cross_updates++;survive&=~bad;if(!survive)break;}
      if(survive)for(const [req,b] of internal[j])if((next&req)===req)blocked|=b;
      visit(j,next,blocked,need-1,survive);
    }
  }
  if(goal>=0 && goal<=13)visit(22,0,0,goal,all);
  return stats;
}



function generatedCapacity(n) {
 const size=2**n, top=(1n<<BigInt(size))-1n, columns=[];
 for(let j=0;j<n;j++){
   let pos=2**j, c=((1n<<BigInt(pos))-1n)<<BigInt(pos);
   for(let w=2*pos;w<size;w*=2)c|=c<<BigInt(w);
   columns.push(c);
 }
 let blocked=0n;
 for(let d=1;3*d<n;d++)for(let a=0;a+3*d<n;a++)
   blocked|=columns[a]&columns[a+d]&columns[a+2*d]&columns[a+3*d];
 const free=top^blocked, counts=[];
 for(let j=0;j<n;j++){
   let carry=columns[j];
   for(let i=0;carry!==0n;i++){
     const old=counts[i]??0n;counts[i]=old^carry;carry&=old;
   }
 }
 const threshold=[],exactBits=[0n,0n,0n,0n],histogram=[],written=[0n,0n,0n,0n];
 let previous=top;
 for(let k=0;k<=15;k++){
   let truth=free;
   for(let i=0;i<counts.length;i++)truth&=((k>>>i)&1)?counts[i]:(top^counts[i]);
   for(let i=0;i<n;i++)truth|=(truth<<BigInt(2**i))&columns[i];
   threshold.push(truth);
   if(k&&k<=14)for(let b=0;b<4;b++)written[b]=((k>>>b)&1)?written[b]|truth:written[b]^(written[b]&truth);
   if(k){
     const cap=previous^truth;
     if((truth&previous)!==truth)throw Error("Broken threshold nesting");
     for(let i=0;i<4;i++)if(((k-1)>>>i)&1)exactBits[i]|=cap;
   }
   previous=truth;
 }
 if(previous!==0n||threshold[0]!==top)throw Error("Capacity range mismatch");
 for(let b=0;b<4;b++)if(written[b]!==exactBits[b])throw Error("Inconsistent written plane");
 const pages=[];
 function split(depth,p){
   if(!depth){pages.push(p);return;}
   const stride=BigInt(1024*2**(depth-1)),mask=(1n<<stride)-1n;
   split(depth-1,p.map(x=>x&mask));split(depth-1,p.map(x=>x>>stride));
 }
 split(13,written);
 if(pages.length!==8192)throw Error("Physical page coverage");
 const raws=pages.map(p=>p.map(v=>v.toString(16).padStart(256,'0')));
 const octets=exactBits.map(w=>w.toString(16).padStart(size/4,"0"));
 const capacity=new Uint8Array(size);
 for(let q=0;q<size/4;q++){
   const ds=octets.map(s=>parseInt(s[s.length-1-q],16));
   const paged=raws[q>>>8].map(s=>parseInt(s[255-(q&255)],16));
   if(ds.some((v,b)=>v!==paged[b]))throw Error("Physical page transposition at "+q);
   for(let b=0;b<4;b++){
     const a=((ds[0]>>>b)&1)|(((ds[1]>>>b)&1)<<1)|(((ds[2]>>>b)&1)<<2)|(((ds[3]>>>b)&1)<<3);
     capacity[4*q+b]=a;histogram[a]=(histogram[a]??0)+1;
   }
 }
 return {capacity,histogram};
}
function parityBits(mask) {
  let x=mask&0x55555555;
  x=(x|(x>>>1))&0x33333333;
  x=(x|(x>>>2))&0x0f0f0f0f;
  x=(x|(x>>>4))&0x00ff00ff;
  return (x|(x>>>8))&65535;
}
const requested=process.argv.slice(2).filter(s=>s!=="--compare-every-inclusion");
const ranks=requested.length?requested.map(Number):[14,13,12,11,10,9,8];
if(!ranks.length||ranks.some(k=>!Number.isInteger(k)||k<8||k>14)||new Set(ranks).size!==ranks.length)throw Error("Use distinct suffix ranks from 8 through 14");
const {capacity}=generatedCapacity(23);
const accepts=(a,b)=>capacity[a]+capacity[b]<=19 || capacity[a+((b&1)<<22)]+capacity[b>>>1]<=19 ||
  capacity[parityBits(a)+(parityBits(b)<<11)]+capacity[parityBits(a>>>1)+(parityBits(b>>>1)<<11)]<=19;
const expected=[80480,806873,2454034,3055630,1605908,275020,3563],rows=[];
for(const k of ranks){
 const words=[],start=Date.now(),left=generateRank(k,words);
 if(words.length!==expected[k-8])throw Error("Left rank mismatch: "+k);
 const right=incremental(words,12,accepts);
 if(right.fails)throw Error("Right counterexample in rank "+k);
 rows.push({k,left,right,ms:Date.now()-start});
 console.log(JSON.stringify(rows.at(-1)));
}
if(ranks.length===7){
 const count=rows.reduce((n,r)=>n+r.right.words,0),nodes=rows.reduce((n,r)=>n+r.right.nodes,0);
 if(count!==8281508||nodes!==178421092)throw Error("Physical aggregate mismatch");
}
