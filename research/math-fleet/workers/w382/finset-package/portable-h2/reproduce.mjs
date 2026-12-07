/** Enumerate every admissible 22-point left half and exhaust its 19-point continuation search. */
import {pathToFileURL} from "node:url";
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
function generateRank(k,output) {
  const words=tailPool(k),len=words.length,goal=22-k;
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
  const stats={population:22,tail_population:k,left_demand:goal,original_tail_masks:len,states:0,empty:0,rank:0,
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


function implicit(words,width=12) {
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
 let nodes=0,leaves=0,farBranches=0,nearBranches=0,maxNodes=0,maxDepth=0,fails=0,rootClosed=0;
 for(const w of words){const word=BigInt(w);let v=0;
  function go(on,available,depth){
   v++;nodes++;maxDepth=Math.max(maxDepth,depth);
   const near=Number((available>>45n)&nearword),far=Number((available>>67n)&farword);
   if(score(near,22)+score(far,23)<=18){leaves++;if(depth===0)rootClosed++;return true;}
   let candidates=near&~Number((on>>45n)&nearword),offset=45;
   if(candidates)nearBranches++;else{candidates=far&~Number((on>>67n)&farword);offset=67;if(candidates)farBranches++;}
   if(!candidates)return false;
   const bit=candidates&-candidates,point=offset+31-Math.clz32(bit),p=1n<<BigInt(point),picked=on|p;
   return go(on,available&~p,depth+1)&&go(picked,available&~prohibited(picked),depth+1);
  }
  if(!go(word,full&~prohibited(word),0))fails++;
  maxNodes=Math.max(maxNodes,v);
 }
 return {words:words.length,width,nodes,leaves,nearBranches,farBranches,rootClosed,maxNodes,maxDepth,fails};
}
export {generateRank,implicit};

if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url){
  const words=[],rank=[];
  const start=Date.now();
  for(let k=14;k>=9;k--)rank.push(generateRank(k,words));
  const leftMs=Date.now()-start;
  words.sort((a,b)=>a-b);
  if(words.length!==265779||words.some((w,i)=>i&&w===words[i-1]))throw Error("Left classification mismatch");
  const raw=Buffer.alloc(words.length*8);
  for(let i=0;i<words.length;i++)raw.writeBigUInt64LE(BigInt(words[i]),8*i);
  const sha256=createHash("sha256").update(raw).digest("hex");
  if(sha256!=="cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0")throw Error("Left checksum mismatch");
  const then=Date.now();
  const right=implicit(words,12);
  if(right.fails||right.nodes!==14724163||right.leaves!==7494971||right.maxDepth!==21)throw Error("Continuation mismatch");
  console.log(JSON.stringify({rank,sha256,right,left_ms:leftMs,right_ms:Date.now()-then},null,2));
}
