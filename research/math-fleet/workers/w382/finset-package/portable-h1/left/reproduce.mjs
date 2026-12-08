/** Regenerate the 21-point physical catalogue directly from the interval rows. */
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";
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


function checkPhysical(w) {
  const low = w >>> 0, high = Math.floor(w / 2**32);
  if (w >= 2**45 || popcount(low) + popcount(high) !== 21) throw Error("Population or width mismatch: " + w);
  for (let d = 1; 3*d < 45; d++) {
    const firstLow = low & ((low >>> d) | (high << (32-d)));
    const firstHigh = high & (high >>> d);
    if ((firstLow & ((firstLow >>> (2*d)) | (firstHigh << (32-2*d)))) ||
        (firstHigh & (firstHigh >>> (2*d)))) throw Error("Arithmetic progression in " + w);
  }
}
if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const expected = [3563,275020,1605908,3055630,2454034,806873,80480];
  const digest = "f0b861b586df0e271086aed0f92bb4b5bd34e02949e756e36405c21ae0223087";
  const selected = new Float64Array(8281508), output = {push(w) {
    if (index >= selected.length) throw Error("Too many physical words");
    checkPhysical(w);
    selected[index++] = w;
  }};
  let index = 0;
  const rank = [];
  for (let k=14; k>=8; k--) {
    const result = generateRank(k,output);
    if (result.physical_words !== expected[14-k]) throw Error("Rank mismatch: " + k);
    rank.push(result);
  }
  if (index !== selected.length) throw Error("Wrong total");
  selected.sort();
  const bytes = Buffer.alloc(selected.length * 8);
  for (let i=0; i<selected.length; i++) {
    if (i && selected[i] === selected[i-1]) throw Error("Duplicate word: " + selected[i]);
    bytes.writeUInt32LE(selected[i] >>> 0,8*i);
    bytes.writeUInt32LE(Math.floor(selected[i] / 2**32),8*i+4);
  }
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  if (sha256 !== digest) throw Error("Wrong left catalogue digest");
  console.log(JSON.stringify({population:21,width:45,words:index,encoding:"sorted u64le",sha256,duplicates:0,rank},null,2));
}
