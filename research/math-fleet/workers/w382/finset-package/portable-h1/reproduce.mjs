/** Regenerate the 21-point physical catalogue directly from the interval rows. */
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

const compareEvery = process.argv.includes("--compare-every-inclusion");
function incremental(words,width=12,classifier=null) {
 const bank=new Uint8Array(1<<width);
 for(let x=1;x<bank.length;x++){
  let g=true;for(let d=1;3*d<width;d++)if(x&(x>>>d)&(x>>>(2*d))&(x>>>(3*d))){g=false;break;}if(g)bank[x]=1+bank[x&(x-1)];}
 for(let bit=1;bit<bank.length;bit*=2)for(let s=0;s<bank.length;s+=2*bit)for(let j=s+bit;j<s+2*bit;j++)if(bank[j-bit]>bank[j])bank[j]=bank[j-bit];
 const layouts={22:[[11,11],[12,10],[10,12],[5,12,5]],23:[[11,12],[12,11],[5,12,6],[6,12,5],[8,8,7]]};
 const full=(1n<<90n)-1n,nearword=(1n<<22n)-1n,farword=(1n<<23n)-1n;
 const score22=new Uint8Array(1<<22),score23=new Uint8Array(1<<23);
 function score(w,n){const cache=n===22?score22:score23;if(cache[w])return cache[w]-1;let out=n===22?13:14;
  for(const row of layouts[n]){let k=w,p=0;for(const len of row){p+=bank[k&((1<<len)-1)];k>>>=len;}out=Math.min(out,p);}
  cache[w]=out+1;return out;
 }
 function prohibited(w){let r=0n;for(let d=1n;d<=29n;d++){const a=w<<d,b=w>>d,c=a<<d,e=b>>d;r|=(a&c&(c<<d))|(b&e&(e>>d))|(a&b&e)|(a&c&b);}return r;}
 let nodes=0,leaves=0,farBranches=0,nearBranches=0,maxNodes=0,maxDepth=0,fails=0,rootClosed=0,compared=0;
 for(const w of words){const word=BigInt(w);let v=0;
  function go(on,available,r,e,o,depth){
   v++;nodes++;maxDepth=Math.max(maxDepth,depth);
   const near=Number((available>>45n)&nearword),far=Number((available>>67n)&farword);
   if(classifier ? classifier(near,far,bank) : score(near,22)+score(far,23)<=18){leaves++;if(depth===0)rootClosed++;return true;}
   let candidates=near&~Number((on>>45n)&nearword),offset=45;
   if(candidates)nearBranches++;else{candidates=far&~Number((on>>67n)&farword);offset=67;if(candidates)farBranches++;}
   if(!candidates)return false;
   const bit=candidates&-candidates,point=offset+31-Math.clz32(bit),p=1n<<BigInt(point),picked=on|p;
   const t=89-point,idx=BigInt(t),half=BigInt(t>>>1);
   const next=((r>>(idx+1n))&(((t&1)?o:e)>>(half+1n)))<<BigInt(point+1);
   if(compareEvery){const rightBits=((1n<<45n)-1n)<<45n;
    if(((available&~next)^(available&~prohibited(picked)))&rightBits)throw Error("Incremental update mismatch");
    compared++;
   }
   const vbit=1n<<idx,hbit=1n<<half;
   return go(on,available&~p,r,e,o,depth+1)&&go(picked,available&~next,r|vbit,(t&1)?e:e|hbit,(t&1)?o|hbit:o,depth+1);
  }
  let r=0n,e=0n,o=0n;
  for(let j=0;j<45;j++)if((word>>BigInt(j))&1n){const t=89-j,b=1n<<BigInt(t>>>1);r|=1n<<BigInt(t);if(t&1)o|=b;else e|=b;}
  if(!go(word,full&~prohibited(word),r,e,o,0))fails++;
  maxNodes=Math.max(maxNodes,v);
 }
 return {words:words.length,width,nodes,leaves,nearBranches,farBranches,rootClosed,maxNodes,maxDepth,fails,compared};
}


function capacities12() {
  const cap=new Uint8Array(1<<12);
  for(let w=1;w<cap.length;w++) {
    let d=1,hits=0;
    for(;3*d<12;d++) {
      hits=w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d));
      if(hits)break;
    }
    if(!hits)cap[w]=cap[w&(w-1)]+1;
    else {
      const b=hits&-hits;
      cap[w]=Math.max(cap[w^b],cap[w^(b<<d)],cap[w^(b<<(2*d))],cap[w^(b<<(3*d))]);
    }
  }
  return cap;
}


function twelveUpper(short) {
  const layouts=[[11,12],[12,11],[5,12,6],[6,12,5],[8,8,7],[11,11,1],[12,10,1],[10,12,1],[5,12,5,1]];
  const a=new Uint8Array(1<<23);
  for(let m=0;m<a.length;m++){
    let k=m<2**22?13:14;
    for(const row of layouts){
      let v=0,x=m;for(const w of row){v+=short[x&((1<<w)-1)];x>>>=w;}
      k=Math.min(k,v);
    }
    a[m]=k;
  }
  return a;
}
function certificateFree(cap,cuts=3) {
  function compressEven(x) {
    x &= 0x55555555;
    x = (x | (x >>> 1)) & 0x33333333;
    x = (x | (x >>> 2)) & 0x0f0f0f0f;
    x = (x | (x >>> 4)) & 0x00ff00ff;
    return (x | (x >>> 8)) & 0xffff;
  }
  return (near,far)=>{
    if(cap[near]+cap[far]<=19)return true;
    if(cuts>=2&&cap[near+(far%2)*2**22]+cap[far>>>1]<=19)return true;
    return cuts>=3&&cap[compressEven(near)+2048*compressEven(far)]+
       cap[compressEven(near>>>1)+2048*compressEven(far>>>1)]<=19;
  };
}

const expected=[3563,275020,1605908,3055630,2454034,806873,80480];
const digest='f0b861b586df0e271086aed0f92bb4b5bd34e02949e756e36405c21ae0223087';
const classify=certificateFree(twelveUpper(capacities12()),3);
const all=new Float64Array(8281508),ranks=[];
let pos=0,nodes=0,leaves=0;
for(let k=14;k>=8;k--){
  const begin=pos;
  const left=generateRank(k,{push(word){
    if(pos>=all.length)throw Error('too many words');
    checkPhysical(word);all[pos++]=word;
  }});
  if(pos-begin!==expected[14-k]||left.physical_words!==pos-begin)throw Error('rank count');
  const right=incremental(all.subarray(begin,pos),12,classify);
  if(right.fails||right.leaves*2-right.nodes!==right.words)throw Error('physical counterexample');
  nodes+=right.nodes;leaves+=right.leaves;ranks.push({rank:k,left,right});
}
if(pos!==all.length)throw Error('missing physical words');all.sort();
const hash=createHash('sha256');
for(let a=0;a<all.length;a+=65536){
  const end=Math.min(a+65536,all.length),bytes=Buffer.alloc(8*(end-a));
  for(let i=a;i<end;i++){if(i&&all[i-1]>=all[i])throw Error('duplicate physical word');
    bytes.writeUInt32LE(all[i]>>>0,8*(i-a));bytes.writeUInt32LE(Math.floor(all[i]/2**32),8*(i-a)+4);}
  hash.update(bytes);
}
const actual=hash.digest('hex');
if(actual!==digest)throw Error('physical catalogue identity');
console.log(JSON.stringify({words:pos,sha256:actual,nodes,leaves,failures:0,ranks},null,2));
