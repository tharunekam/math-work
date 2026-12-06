/** Split the large natural-number arguments of the exact distance-four checker. */
import {createHash} from "node:crypto";
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {dirname,join} from "node:path";

function limitLookupWords(source,slotsPerChunk,blocksPerChunk,hash,bytes) {
  const original=source;
  const bitLength=z=>z===0n?0:z.toString(2).length;
  function decision(name,chunks){
    if(!chunks.length)throw Error("empty natural table");
    function choose(lo,hi,level){
      if(hi-lo===1)return "0x"+chunks[lo].toString(16);
      const mid=(lo+hi)>>1, tab="  ".repeat(level);
      return "if i < "+mid+" then\n"+tab+"  "+choose(lo,mid,level+1)+"\n"+tab+"else\n"+tab+"  "+choose(mid,hi,level+1);
    }
    return "private def "+name+" (i : ℕ) : ℕ :=\n  if "+chunks.length+" ≤ i then 0 else\n    "+choose(0,chunks.length,2);
  }
  const checked=[];
  const field=/private def (\w+)Data : ℕ := (0x[0-9a-f]+)\n\nprivate def \1 \(i : ℕ\) : ℕ :=\n  \(\1Data >>> \((\d+)\*i\)\) &&& (\d+)/g;
  source=source.replace(field,(decl,name,raw,widthText,maskText)=>{
    const width=Number(widthText), word=BigInt(raw), mask=BigInt(maskText);
    if(mask!==(1n<<BigInt(width))-1n)throw Error("word mask differs");
    const len=Math.ceil(bitLength(word)/width);
    if(len<=slotsPerChunk)return decl;
    const blockWidth=BigInt(slotsPerChunk*width), chunkMask=(1n<<blockWidth)-1n, chunks=[];
    for(let at=0;at<len;at+=slotsPerChunk)chunks.push((word>>BigInt(at*width)) & chunkMask);
    for(let i=0;i<len+slotsPerChunk;i++){
      const packed=chunks[Math.floor(i/slotsPerChunk)]||0n, actual=(packed>>BigInt(width*(i%slotsPerChunk)))&mask;
      if(actual!==((word>>BigInt(width*i))&mask))throw Error("changed addressed word "+name);
    }
    checked.push({name,entries:len,original_bits:bitLength(word),largest_chunk_bits:Math.max(...chunks.map(bitLength)),groups:chunks.length});
    return decision(name+"Chunk",chunks)+"\n\nprivate def "+name+" (i : ℕ) : ℕ :=\n"+
      "  ("+name+"Chunk (i/"+slotsPerChunk+") >>> ("+width+"*(i%"+slotsPerChunk+"))) &&& "+maskText;
  });
  const dataMatch=original.match(/^private def blockData : ℕ := (0x[0-9a-f]+)$/m);
  const starts=original.match(/^private def blockStartData : ℕ := (0x[0-9a-f]+)\n\nprivate def blockStart \(i : ℕ\) : ℕ :=\n  \(blockStartData >>> \((\d+)\*i\)\) &&& (\d+)$/m);
  const rootMatch=original.match(/private theorem allRows \(i : Fin (\d+)\)/);
  if(!dataMatch||!starts||!rootMatch)throw Error("unrecognized direct-address certificate");
  const data=BigInt(dataMatch[1]), packed=BigInt(starts[1]), width=Number(starts[2]), mask=BigInt(starts[3]);
  const oldStart=i=>Number((packed>>BigInt(width*i))&mask);
  const count=Math.ceil(Number(rootMatch[1])/16),chunks=[];
  for(let k=0;k<count;k+=blocksPerChunk){
    const a=oldStart(k),b=oldStart(Math.min(count,k+blocksPerChunk));
    if(b<=a)throw Error("invalid row interval");
    chunks.push((data>>BigInt(a))% (1n<<BigInt(b-a)));
  }
  for(let k=0;k<count+2*blocksPerChunk;k++){
    const a=oldStart(k),b=oldStart(k+1),base=oldStart(Math.floor(k/blocksPerChunk)*blocksPerChunk);
    const m=1n<<BigInt(Math.max(0,b-a)),part=chunks[Math.floor(k/blocksPerChunk)]||0n;
    if((part>>BigInt(Math.max(0,a-base)))%m!==(data>>BigInt(a))%m)throw Error("changed variable length block "+k);
  }
  checked.push({name:"blockData",entries:count,original_bits:bitLength(data),largest_chunk_bits:Math.max(...chunks.map(bitLength)),groups:chunks.length});
  const old=source.indexOf(dataMatch[0]);if(old<0)throw Error("missing original numeric payload");
  source=source.slice(0,old)+decision("rowWords",chunks)+source.slice(old+dataMatch[0].length);
  const pattern="  (blockLength i,(blockData >>> first) % (2^(past-first)))";
  if(source.split(pattern).length!==2)throw Error("unexpected block decoder");
  source=source.replace(pattern,"  let group := i/"+blocksPerChunk+"\n  let offset := first - blockStart (group*"+blocksPerChunk+")\n  (blockLength i,(rowWords group >>> offset) % (2^(past-first)))");
  return {source,stats:{slotsPerChunk,blocksPerChunk,originalSource:hash(original),outputSource:hash(source),bytes:bytes(source),checked}};
}

const [worker,output]=process.argv.slice(2);
if(!worker||!output)throw Error("usage: factor_direct_words.mjs WORKER OUTPUT");
const read=p=>readFileSync(join(worker,p),"utf8");
const hash=s=>createHash("sha256").update(s,"utf8").digest("hex");
const original=JSON.parse(read("publication/all-distances.json")).rows[5];
const expected=JSON.parse(read("checker/compact-d4-index-banks.json"));
const raw=read(original.source);
if(hash(raw)!==original.sha256||original.path!==expected.path)throw Error("wrong clean distance-four source");
const {source,stats}=limitLookupWords(raw,expected.slotsPerChunk,expected.blocksPerChunk,hash,s=>Buffer.byteLength(s,"utf8"));
if(stats.outputSource!==expected.outputSource || stats.bytes!==expected.bytes || stats.bytes>524288 ||
   JSON.stringify(stats.checked)!==JSON.stringify(expected.checked) || source!==read(expected.source))
  throw Error("reconstructed proof or indexed-word receipt differs");
const dest=join(output,original.path);
mkdirSync(dirname(dest),{recursive:true});
writeFileSync(dest,source,"utf8");
console.log(JSON.stringify(stats));
