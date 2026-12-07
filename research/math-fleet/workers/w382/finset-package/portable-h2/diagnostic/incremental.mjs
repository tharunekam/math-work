/** Independently replay the complete right traversal using incremental forward completions. */
import {pathToFileURL} from "node:url";
import {generateRank} from "../reproduce.mjs";
const compareEvery = process.argv.includes("--compare-every-inclusion");
export function incremental(words,width=12,classifier=null) {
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

if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url){
 const expected=[1680655,4957051,5212424,2417915,448867,7251];
 const results=[];
 for(let k=14;k>=9;k--){const words=[];generateRank(k,words);const start=Date.now(),result=incremental(words);
  if(result.fails||result.nodes!==expected[k-9])throw Error("Rank "+k+" right search mismatch");
  results.push({tail_population:k,...result,ms:Date.now()-start});}
 console.log(JSON.stringify(results,null,2));
}
