import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import path from "node:path";
const audit=JSON.parse(readFileSync(new URL("receipt.json",import.meta.url),"utf8"));
const upstream=process.argv[2];if(!upstream)throw Error("pass a checkout of the immutable sponsor commit");
const body=audit.original_source.map(p=>{const s=readFileSync(path.join(upstream,p.path),"utf8");if(createHash("sha256").update(s).digest("hex")!==p.sha256)throw Error("sponsor bytes differ");return s;});
const array=name=>body[0].match(new RegExp("def "+name+"[^\\n]*#\\[([^\\]]+)\\]"))[1].split(",").map(Number);
async function sponsorExample(feed,masks,n,gaps,width){
 const cut=1+7*n,age=cut-16,ext=gaps.reduce((z,k)=>z|(1n<<BigInt(k)),0n),head=(ext<<2n)|BigInt(feed[0]);
 if(width+2<=32||width+2>=64)throw Error('this independent two-limb audit needs a 33–63 bit strip');
 const topMask=(1<<(width+2-32))-1;
 let low=Number(head&0xffffffffn)>>>0,high=Number(head>>32n)>>>0,phase=0;
 for(let t=0;t<age;t++){
  const shifted1=(high<<1)|(low>>>31),shifted2=(high<<2)|(low>>>30);
  high=(high^(shifted1|shifted2))&topMask;phase=(phase+1)%28;
  low=((low^((low<<1)|(low<<2)))&0xfffffffc)|feed[phase];
 }
 const packed=BigInt(high>>>0)<<32n|BigInt(low>>>0),m=masks[age===0?0:1+(age-1)%8];
 let bottom=0n;for(let d=0;d<16;d++){const site=d<8?d:8+(d-8)%7;if(m&(1<<site))bottom|=1n<<BigInt(d);}
 const window=bottom|((packed>>2n)<<16n),F=x=>(x>>1n)^(x|(x<<1n));
 const bits=[];let x=window;for(let t=0;t<16+width;t++){bits.push(Number(x&1n));x=F(x);}
 const status=Array.from({length:width},(_,i)=>((cut+i)%2===1?bits[16+i]:bits[14+i]|bits[16+i]));
 const offset=status.indexOf(0),time=offset<0?null:cut+offset;
 let reference;
 if(n<=121){let raw=(1n<<2n)|(1n<<4n)|(ext<<BigInt(cut));for(let i=0;i<n;i++)raw|=1n<<BigInt(1+7*i);
  const tr=[];for(let t=0;t<cut+width;t++){tr.push(Number(raw&1n));raw=F(raw);}
  const all=tr.map((b,t)=>t===0?1-b:t%2?b:b|tr[t-2]);
  if(!all.slice(0,cut).every(Boolean)||!status.every((v,i)=>v===all[cut+i]))throw Error('full literal seed and moving window disagree');
  reference={full_literal_ticks:tr.length,all_equal:true};
 }
 return {n,gaps,width,cut,age,strip:packed.toString(16),window:window.toString(16),offset,first_global_failure:time,weight:n+2+gaps.length,excess:time===null?null:time-7*(n+2+gaps.length),last_trace:bits.slice(-9).join(''),last_tests:status.slice(-9).join(''),reference};
}
for(const expected of [...audit.finite_checks,audit.example]){
 const actual=await sponsorExample(array("feedTable"),array("masks"),expected.n,expected.gaps,expected.width);
 if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("finite check differs for "+expected.n);
}
console.log(JSON.stringify(audit.example));
