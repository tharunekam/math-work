/** Reconstruct all physical 22-point left profiles from six independently packed 23-site tail pools. */
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
const bytes=readFileSync(new URL("../../../census/population22.u64le",import.meta.url));
if(createHash("sha256").update(bytes).digest("hex")!=="cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0")
 throw Error("Original census hash mismatch");
function physical(population,observe){if(population!==22)throw Error("Invalid population");for(let i=0;i<bytes.length;i+=8)observe(Number(bytes.readBigUInt64LE(i)));}
function popcount(x){let n=0;for(;x;x&=x-1)n++;return n;}function smallCap(){
 const cap=new Uint8Array(4096);
 for(let m=1;m<4096;m++){let free=true;for(let d=1;3*d<12;d++)if(m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d))){free=false;break;}if(free)cap[m]=popcount(m);}
 for(let b=1;b<4096;b*=2)for(let m=0;m<4096;m++)if(m&b)cap[m]=Math.max(cap[m],cap[m^b]);
 const room=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13],cache=new Uint8Array(1<<22),layouts=[[11,11],[12,10],[10,12],[5,12,5],[6,10,6]];
 return (w,n)=>{let c=cache[w];if(c)return Math.min(c-1,room[n]);let bg=13;for(const cuts of layouts){let v=w,total=0;for(const k of cuts){total+=cap[v&((1<<k)-1)];v>>>=k;}bg=Math.min(bg,total);}cache[w]=bg+1;return Math.min(bg,room[n]);};
}
function censusInput(population) {
  const split=2**22, offset=new Uint32Array(split+1);
  physical(population,w=>{offset[(w%split)+1]++;});
  for(let i=0;i<split;i++)offset[i+1]+=offset[i];
  const tails=new Uint32Array(offset[split]),write=offset.slice();
  physical(population,w=>{const l=w%split;tails[write[l]++]=Math.floor(w/split);});
  return {offset,tails};
}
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
function packedCensus(pop,k,source,cap) {
  const words=tailPool(k),len=words.length,goal=pop-k;
  const where=new Int32Array(2**23).fill(-1);
  const buckets=Array.from({length:23},()=>new Uint32Array(Math.ceil(len/32)));
  for(let i=0;i<len;i++){
    let x=words[i];where[x]=i;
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
  const stats={population:pop,tail_population:k,left_demand:goal,original_tail_masks:len,states:0,empty:0,rank:0,
    completed_left:0,nonempty_left:0,physical_words:0,cross_updates:0,maximum_tail_options:0};
  function visit(n,left,banned,need,candidates) {
    stats.states++;
    if(!candidates){stats.empty++;return;}
    if(need===0){
      stats.completed_left++;
      let bits=0n;const a=source.offset[left],b=source.offset[left+1];
      for(let i=a;i<b;i++){
        const suffix=source.tails[i],idx=where[suffix];
        if(idx<0)throw Error('external word has wrong tail rank');
        bits|=1n<<BigInt(idx);
      }
      if(bits!==candidates)throw Error('unlisted or spurious actual suffix: '+[left,pop,k]);
      stats.nonempty_left++;stats.physical_words+=b-a;
      stats.maximum_tail_options=Math.max(stats.maximum_tail_options,b-a);
      return;
    }
    if(cap(((2**n)-1)&~banned,n)<need){stats.rank++;return;}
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

const base=censusInput(22),cap=smallCap();
for(let tail=14;tail>=9;tail--)console.log(JSON.stringify(packedCensus(22,tail,base,cap)));
