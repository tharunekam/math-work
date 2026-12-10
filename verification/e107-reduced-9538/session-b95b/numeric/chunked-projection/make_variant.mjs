import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const sha=s=>createHash('sha256').update(s).digest('hex');
const [input,output]=process.argv.slice(2);
if(!input||!output)throw Error('usage: node SCRIPT input.lean output.lean');
const source=readFileSync(input,'utf8');
if(sha(source)!=='19b2e597fd1218a13de26c5414e6a6bebcc30d0552c229e07403411889816335')throw Error('wrong bound baseline');
function chunkPackedRaw(source) {
 const marker="namespace E107PackedRawB95b\n",start=source.indexOf(marker),stop=source.indexOf("end E107PackedRawB95b",start);
 if(start<0||stop<start)throw Error("missing namespace");const end=stop+"end E107PackedRawB95b".length,block=source.slice(start,end);
 const m=block.match(/private def packed : Nat := (0x[0-9a-f]+)/);if(!m)throw Error("missing packed Nat");
 const full=BigInt(m[1]),rowMask=(1n<<38n)-1n,chunkMask=(1n<<4864n)-1n,chunks=[];
 for(let i=0;i<9538;i+=128)chunks.push((full>>BigInt(38*i))&chunkMask);
 for(let i=0;i<9538;i++)if(((full>>BigInt(38*i))&rowMask)!==((chunks[Math.floor(i/128)]>>BigInt(38*(i%128)))&rowMask))throw Error("row mismatch "+i);
 const decl="private def packed : Array Nat := #[\n  "+chunks.map(x=>"0x"+x.toString(16)).join(",\n  ")+"\n]";
 let next=block.replace(m[0],decl);const old="    let word := (packed >>> (38 * i)) &&& 274877906943";
 if(next.split(old).length!==2)throw Error("reader mismatch");next=next.replace(old,"    let chunk := packed[i / 128]?.getD 0\n    let word := (chunk >>> (38 * (i % 128))) &&& 274877906943");
 return source.slice(0,start)+next+source.slice(end);
}
const result=chunkPackedRaw(source);
if(Buffer.byteLength(result)>524288)throw Error('over stock byte limit');
writeFileSync(output,result);
console.log(JSON.stringify({status:'UNVERIFIED_DIAGNOSTIC_VARIANT',bytes:Buffer.byteLength(result),sha256:sha(result)}));
