import { readFileSync,writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { gunzipSync } from "node:zlib";
import { pathToFileURL } from "node:url";

export function changePositions(source, forward, archive) {
  const blockPattern = /private def rowBlocks : Array \(ℕ × ℕ\) := #\[([\s\S]*?)\]\n/;
  const match = source.match(blockPattern);
  if (!match) throw Error("missing paired graph blocks");
  const pairs = [...match[1].matchAll(/\((0x[0-9a-f]+),(0x[0-9a-f]+)\)/g)].map(m=>[BigInt(m[1]),BigInt(m[2])]);
  const baseLiteral = source.match(/private def bases : Array ℕ := #\[([^\]]*)\]/)[1];
  const bases = [...baseLiteral.matchAll(/0x[0-9a-f]+/g)].map(m=>BigInt(m[0]));
  const total = Number(source.match(/local_search_conclude \(total := (\d+)\)/)[1]);
  if (archive && archive.rows.length !== total) throw Error("row count differs");
  const bit = n => 1n << BigInt(n);
  const low = (word,n) => word & (bit(n)-1n);
  const width = x => x === 0n ? 0 : x.toString(2).length;
  const choose = Array.from({length:211},()=>[]);
  for (let n=0; n<=210; n++) {
    choose[n][0]=1n;
    for(let k=1;k<=n;k++)choose[n][k]=(choose[n-1]?.[k-1]??0n)+(choose[n-1]?.[k]??0n);
  }
  const fresh = [], statistics = {rows:0, changes:0, oldRankBits:0, directBits:0, oldScanSteps:0};
  for (const [lens,data] of pairs) {
    const lengthWidth=Number(lens & 15n), mask=bit(lengthWidth)-1n;
    let fields=lens>>4n, offset=0;
    const words=[];
    for(let slot=0; slot<16 && statistics.rows<total; slot++) {
      const row=statistics.rows, originalLength=Number(fields & mask);
      fields >>= BigInt(lengthWidth);
      const input=low(data >> BigInt(offset),originalLength);
      offset+=originalLength;
      let cursor=0;
      const unary=()=>{let n=0;while(!(low(input>>BigInt(cursor++),1))){if(++n>64)throw Error("bad unary");}return n;};
      const order=21-unary(), gamma=unary(), count=Number(bit(gamma)+low(input>>BigInt(cursor),gamma)-1n);
      cursor+=gamma;
      const size=order*(order-1)/2, choices=choose[size]?.[count];
      if(!choices)throw Error("impossible edge count");
      const rankBits=width(choices-1n), positions=[];
      let rank=0n;
      if(forward) {
        rank=low(input>>BigInt(cursor),rankBits);
        if(rank>=choices)throw Error("rank too large");
        let residual=rank, left=count;
        for(let p=size-1; p>=0&&left; p--) {
          const skip=choose[p][left]??0n;
          if(skip<=residual) {positions.push(p);residual-=skip;left--;}
        }
        if(left||residual!==0n)throw Error("invalid colex rank");
        positions.reverse();
      } else {
        for(let k=0;k<count;k++) {
          const p=Number(low(input>>BigInt(cursor+8*k),8));
          if(p>=size || (k && p<=positions[k-1])) throw Error("invalid explicit position");
          positions.push(p);rank+=choose[p][k+1]??0n;
        }
        if(rank>=choices)throw Error("unencodable edge list");
      }
      if(archive) {
        const [n,edges]=archive.rows[row];
        if(n!==order)throw Error("graph order changed");
        let expected=0n;
        for(const [u,v] of edges) {
          const a=Math.max(u,v), b=Math.min(u,v);
          expected |= bit(a*(a-1)/2+b);
        }
        const diff=positions.reduce((value,p)=>value|bit(p),0n);
        if((low(bases[row>>5],size)^diff)!==expected)throw Error("original graph changed");
      }
      const bytes=positions.reduceRight((word,p)=>(word<<8n)|BigInt(p),0n);
      const previous=forward?rankBits:8*count, next=forward?8*count:rankBits;
      const value=low(input,cursor) | ((forward?bytes:rank)<<BigInt(cursor)) |
        ((input>>BigInt(cursor+previous))<<BigInt(cursor+next));
      const length=originalLength-previous+next;
      if(length<0 || width(value)>length)throw Error("invalid recoded length");
      words.push([length,value]);
      statistics.rows++;statistics.changes+=count;statistics.oldRankBits+=rankBits;
      statistics.directBits+=8*count;statistics.oldScanSteps+=count?size-positions[0]:0;
    }
    if(fields || (data>>BigInt(offset)))throw Error("trailing original graph bits");
    const w=Math.max(...words.map(([length])=>width(BigInt(length))));
    let sz=BigInt(w), packed=0n, pos=0;
    words.forEach(([length,word],i)=>{sz |= BigInt(length)<<BigInt(4+w*i);packed|=word<<BigInt(pos);pos+=length;});
    fresh.push("(0x"+sz.toString(16)+",0x"+packed.toString(16)+")");
  }
  if(statistics.rows!==total)throw Error("missing rows");
  const text="private def rowBlocks : Array (ℕ × ℕ) := #[\n  "+fresh.join(",\n  ")+"]\n";
  return {source:source.replace(match[0],text),statistics};
}

if(process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [input,graphFile,output,manifestFile,distanceText]=process.argv.slice(2);
  const distance=Number(distanceText), metadata=JSON.parse(readFileSync(manifestFile,"utf8")).numerical_sources.find(x=>x.distance===distance);
  if(!metadata)throw Error("unknown finite certificate");
  const original=readFileSync(input,"utf8"), graph=JSON.parse(gunzipSync(readFileSync(graphFile)));
  const sha=source=>createHash("sha256").update(source,"utf8").digest("hex");
  if(sha(original)!==metadata.original_sha256 || graph.distance!==distance)throw Error("original source identity mismatch");
  const result=changePositions(original,true,graph);
  const inverse=changePositions(result.source,false);
  if(inverse.source!==original || sha(result.source)!==metadata.position_table_sha256)throw Error("source or inverse mismatch");
  for(const [key,value] of Object.entries(result.statistics)) if(metadata[key]!==value)throw Error("changed recoding count " + key);
  writeFileSync(output,result.source,"utf8");
  console.log(JSON.stringify({distance,...result.statistics,restored_original:true}));
}
