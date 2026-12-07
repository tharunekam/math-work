/** Reproduce the zero-payload H2 continuation algorithm from the original numeric ranges. */
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
const local=p=>new URL(p,import.meta.url);
const raw=readFileSync(local("../../../census/population22.u64le"));
if(createHash("sha256").update(raw).digest("hex")!=="cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0")
  throw Error("Catalogue hash mismatch");
const ranges=JSON.parse(readFileSync(local("../../../forest/full22-plan.json"),"utf8")).parts;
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
for(const [range,{first,stop}] of ranges.entries()){
  const words=[];for(let i=first;i<stop;i++)words.push(Number(raw.readBigUInt64LE(8*i)));
  const result=implicit(words,12);
  if(result.fails)throw Error("Continuation found in range " + range);
  console.log(JSON.stringify({range,first,stop,...result}));
}
