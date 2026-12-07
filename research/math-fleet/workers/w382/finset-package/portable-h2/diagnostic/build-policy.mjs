/** Build all three lookup stages directly from the 12-site physical capacity function. */
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
const source=readFileSync(process.argv[2],"utf8");
const cap=new Uint8Array(4096);
for(let mask=1;mask<cap.length;mask++){
  let legal=true;
  for(let d=1;3*d<12;d++)if(mask&(mask>>>d)&(mask>>>(2*d))&(mask>>>(3*d)))legal=false;
  if(legal)cap[mask]=1+cap[mask&(mask-1)];
}
for(let bit=1;bit<4096;bit*=2){
  for(let mask=0;mask<4096;mask++)if(mask&bit)cap[mask]=Math.max(cap[mask],cap[mask^bit]);
}
const layouts=[[[11,11],[12,10],[10,12],[5,12,5]],[[11,12],[12,11],[5,12,6],[6,12,5],[8,8,7]]];
function label(mask,family){
  const values=layouts[family].map(parts=>{
    let w=mask,sum=0;
    for(const n of parts){sum+=cap[w&((1<<n)-1)];w>>>=n;}
    return Math.min(13+family,sum);
  });
  const best=Math.min(...values);
  return 8*best+values.indexOf(best);
}
const full=2**23;
const banks=[new Uint32Array(full),new Uint32Array(full)];
for(let family=0;family<2;family++){
  const size=2**(22+family);
  for(let m=0;m<size;m++)banks[family][m]=label(m,family);
}
banks[0].copyWithin(2**22,0,2**22);
const layers=[null],counts=[113];
for(let depth=1;depth<=23;depth++){
  const nodes=[],index=new Map();
  for(const words of banks){
    const length=full>>>(depth-1);
    for(let j=0;j<length;j+=2){
      const low=words[j],high=words[j+1],key=low*2**22+high;
      let id=index.get(key);
      if(id===undefined){id=nodes.length;index.set(key,id);nodes.push([low,high]);}
      words[j>>>1]=id;
    }
  }
  layers.push(nodes);counts.push(nodes.length);
}
if(banks[0][0]!==0 || banks[1][0]!==1)throw Error("Root rank mismatch");
const stages=[["bottom",0,5,32],["middle",5,10,32],["top",10,23,64]],summary=[];
for(const [name,lower,upper,pageSize] of stages){
  const bits=Math.ceil(Math.log2(counts[lower])),stride=2**(upper-lower),rows=[];
  for(let state=0;state<counts[upper];state++){
    for(let first=0;first<stride;first+=pageSize){
      let encoded=0n;
      for(let digit=first+pageSize-1;digit>=first;digit--){
        let child=state;
        for(let i=upper;i>lower;i--)child=layers[i][child][(digit>>>(i-lower-1))&1];
        encoded=(encoded<<BigInt(bits))+BigInt(child);
      }
      rows.push("0x"+encoded.toString(16));
    }
  }
  const start=source.indexOf("private def "+name+" : Array Nat := #[");
  const raw=source.slice(start,source.indexOf("]",start)).match(/0x[0-9a-f]+/g);
  if(start<0||raw.length!==rows.length||rows.some((row,i)=>raw[i]!==row))throw Error(name+" mismatch");
  summary.push({name,rows:rows.length,bits,page_size:pageSize,bytes:rows.length*pageSize*bits/8,
                source_rows_sha256:createHash("sha256").update(rows.join("\n")+"\n").digest("hex")});
}
console.log(JSON.stringify({levels:counts,stages:summary},null,2));
