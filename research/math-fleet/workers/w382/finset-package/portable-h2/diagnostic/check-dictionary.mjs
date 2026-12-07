/** Reconstruct every sparse node and compare every ranked word, truth bit and column with direct enumeration. */
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";

const text=readFileSync(process.argv[2],"utf8");
const start=text.indexOf("private def pages");
const stop=text.indexOf("private def bank",start);
if(start<0||stop<start)throw Error("Missing dictionary");
const nodes=[[-1,0,0],[-1,1,1]],size=[0,1],truth=[0n,1n];
const encoded=[];
for(const [,nText,mText,cText] of text.slice(start,stop).matchAll(/\((\d+),(\d+),(0x[0-9a-f]+)\)/g)){
  const n=Number(nText),m=Number(mText);
  let code=BigInt(cText);
  for(let j=0;j<m;j++){
    const low=Number(code&65535n),high=Number((code>>16n)&65535n);
    code>>=32n;
    if(low>=nodes.length||high===0||high>=nodes.length||nodes[low][0]>=n||nodes[high][0]>=n)throw Error("Malformed node");
    encoded.push(low&255,low>>>8,high&255,high>>>8);
    nodes.push([n,low,high]);
    size.push(size[low]+size[high]);
    truth.push(truth[low]|(truth[high]<<BigInt(2**n)));
  }
  if(code)throw Error("Trailing node pair");
}
const sha256=createHash("sha256").update(Buffer.from(encoded)).digest("hex");
if(nodes.length!==22328||sha256!=="dd6d924fd684e88582ca1c71f8fcc4ce7e5920cbbe70c5b902860d24821c4309")throw Error("Dictionary checksum mismatch");
const pools=Array.from({length:6},()=>[]);
for(let w=0;w<2**23;w++){
  let k=0;for(let x=w;x;x&=x-1)k++;
  if(k<9||k>14)continue;
  let free=true;
  for(let d=1;3*d<23;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){free=false;break;}
  if(free)pools[k-9].push(w);
}
function pack(chunks){
  let hex="";
  for(let j=chunks.length-1;j>=0;j--)hex+=chunks[j].toString(16).padStart(8,"0");
  return BigInt("0x"+(hex||"0"));
}
for(let k=0;k<6;k++){
  const root=22322+k,pool=pools[k],literal=new Uint32Array(2**18);
  if(size[root]!==pool.length)throw Error("Rank count mismatch");
  for(let i=0;i<pool.length;i++){
    const word=pool[i];literal[word>>>5]|=1<<(word&31);
    let remaining=i,id=root,recovered=0;
    while(id>1){const [n,l,h]=nodes[id];if(remaining<size[l])id=l;else{remaining-=size[l];recovered+=2**n;id=h;}}
    if(id!==1||remaining!==0||recovered!==word)throw Error("Rank selection mismatch");
  }
  if(pack(literal)!==truth[root])throw Error("Truth set mismatch");
}
for(let site=0;site<23;site++){
  const col=[0n,0n];
  for(let j=2;j<nodes.length;j++){
    const [n,l,h]=nodes[j];
    const upper=site===n?((1n<<BigInt(size[h]))-1n):col[h];
    col.push(col[l]|(upper<<BigInt(size[l])));
  }
  for(let k=0;k<6;k++){
    const pool=pools[k],literal=new Uint32Array(Math.ceil(pool.length/32));
    for(let i=0;i<pool.length;i++)if(pool[i]&(1<<site))literal[i>>>5]|=1<<(i&31);
    if(col[22322+k]!==pack(literal))throw Error("Physical column mismatch");
  }
}
console.log(JSON.stringify({nodes:nodes.length-2,bytes:encoded.length,sha256,truth_bits_checked:6*2**23,ranked_words_checked:pools.reduce((s,p)=>s+p.length,0),columns_checked:6*23}));
