/** Physical 45-site populations and exact capacities on 23 sites. */
import {createHash} from "node:crypto";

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
export function generateRank(k,output,population=21) {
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


function checkPhysical(w, population) {
  const low = w >>> 0, high = Math.floor(w / 2**32);
  if (w >= 2**45 || popcount(low) + popcount(high) !== population) throw Error("Population or width mismatch: " + w);
  for (let d = 1; 3*d < 45; d++) {
    const firstLow = low & ((low >>> d) | (high << (32-d)));
    const firstHigh = high & (high >>> d);
    if ((firstLow & ((firstLow >>> (2*d)) | (firstHigh << (32-2*d)))) ||
        (firstHigh & (firstHigh >>> (2*d)))) throw Error("Arithmetic progression in " + w);
  }
}


function population32(n) {
  n -= (n >>> 1) & 0x55555555;
  n = (n & 0x33333333) + ((n >>> 2) & 0x33333333);
  return (((n + (n >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}


export function cap23(){
  const cap=new Uint8Array(1<<23);
  for(let m=1;m<cap.length;m++){
    let free=true;
    for(let d=1;d<=7;d++)if(m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d))){free=false;break;}
    if(free)cap[m]=population32(m);
  }
  for(let b=1;b<cap.length;b*=2)for(let start=0;start<cap.length;start+=2*b)
    for(let j=0;j<b;j++)if(cap[start+j]>cap[start+b+j])cap[start+b+j]=cap[start+j];
  return cap;
}



export function orderedLeft(population) {
  const counts = new Map([[21,8281508],[22,265779],[23,2892],[24,2]]);
  if (!counts.has(population)) throw Error("Choose left population 21, 22, 23 or 24");
  const expected = counts.get(population);
  const catalog = new Float64Array(expected);
  let pos = 0;
  for (let k=14; k>=population-13; k--) {
    const begin = pos;
    const rank = generateRank(k,{push(word) {
      checkPhysical(word,population);
      if (pos===catalog.length) throw Error("Left catalogue overflow");
      catalog[pos++] = word;
    }},population);
    if (rank.physical_words!==pos-begin) throw Error("Different generated rank population");
  }
  if (pos!==expected) throw Error("Incomplete left ranks");
  catalog.sort();
  const sourceDigest=createHash("sha256");
  for (let start=0; start<pos; start+=65536) {
    const stop=Math.min(start+65536,pos), chunk=Buffer.alloc(8*(stop-start));
    for (let i=start; i<stop; i++) {
      if (i>0 && catalog[i-1]>=catalog[i]) throw Error("Duplicate left mask");
      chunk.writeBigUInt64LE(BigInt(catalog[i]),8*(i-start));
    }
    sourceDigest.update(chunk);
  }
  const leftHash=sourceDigest.digest("hex");
  if (population===21 && leftHash!=="f0b861b586df0e271086aed0f92bb4b5bd34e02949e756e36405c21ae0223087")
    throw Error("Different physical left population");

  return {catalog, leftHash, size: pos};
}
