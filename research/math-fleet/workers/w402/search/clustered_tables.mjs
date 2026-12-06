import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";

function maskBits(width) {
  return (1n << BigInt(width)) - 1n;
}

function field(word,width,index) {
  return (word >> BigInt(width*index)) & maskBits(width);
}

function bitWidth(word) {
  return Math.max(1,word.toString(2).length);
}

function table(name,pages) {
  const lines=[];
  function branch(lo,hi,indent) {
    if(hi-lo===1) {
      lines.push(indent+"0x"+pages[lo].toString(16));
      return;
    }
    const mid=Math.floor((lo+hi)/2);
    lines.push(indent+"if i < "+mid+" then");
    branch(lo,mid,indent+"  ");
    lines.push(indent+"else");
    branch(mid,hi,indent+"  ");
  }
  lines.push("private def "+name+" (i : ℕ) : ℕ :=");
  lines.push("  if "+pages.length+" ≤ i then 0 else");
  branch(0,pages.length,"    ");
  return lines.join("\n")+"\n\n";
}

export function clusterTables(source,group=8,targetBits=4096) {
  const total=Number(source.match(/_conclude \(total := (\d+)\)/)?.[1]);
  if(!total||!Number.isInteger(group)||group<1||group>32)throw Error("invalid source or group");
  const blocks=Math.ceil(total/16);
  const lit=name=>{
    const found=source.match(new RegExp("^private def "+name+" : ℕ := (0x[0-9a-f]+)$","m"));
    if(!found)throw Error("missing natural literal "+name);
    return BigInt(found[1]);
  };
  const physical=source.includes("private def blockLengthData : ℕ");
  const s=lit(physical?"blockLengthData":"blockSizes"),o=lit(physical?"blockStartData":"blockOffsets"),v=lit("blockData");
  const sizing=physical?source.match(/blockLengthData >>> \((\d+)\*i\)/):source.match(/blockSizes >>> \((\d+)\*i\)/);
  const indexing=physical?source.match(/blockStartData >>> \((\d+)\*i\)/):source.match(/blockOffsets >>> \((\d+)\*i\)/);
  const sw=Number(sizing?.[1]),ow=Number(indexing?.[1]);
  if(!sw||!ow||field(o,ow,0)!==0n)throw Error("invalid original bit fields");
  const lengths=[],starts=[],words=[];
  for(let i=0;i<blocks;i++){
    const low=field(o,ow,i),high=field(o,ow,i+1);
    if(high<=low||high>BigInt(bitWidth(v))+1n)throw Error("invalid block interval");
    starts.push(low);lengths.push(field(s,sw,i));words.push((v>>low)&maskBits(Number(high-low)));
  }
  starts.push(field(o,ow,blocks));
  const pages=[],span=[];
  for(let i=0;i<blocks;i+=group)span.push(starts[Math.min(i+group,blocks)]-starts[i]);
  const pw=bitWidth(span.reduce((x,y)=>x>y?x:y,0n));
  const wordOffset=sw*group+pw*(group+1);
  let checked=0;
  for(let i=0;i<blocks;i+=group){
    const end=Math.min(i+group,blocks),begin=starts[i];
    let sizes=0n,offsets=0n;
    for(let j=i;j<end;j++){
      sizes|=lengths[j]<<BigInt(sw*(j-i));
      offsets|=(starts[j]-begin)<<BigInt(pw*(j-i));
    }
    const last=starts[end]-begin;
    for(let j=end-i;j<=group;j++)offsets|=last<<BigInt(pw*j);
    const raw=(v>>begin)&maskBits(Number(last));
    const page=sizes|(offsets<<BigInt(sw*group))|(raw<<BigInt(wordOffset));
    pages.push(page);
    for(let j=0;j<group;j++){
      const left=field(page>>BigInt(sw*group),pw,j),right=field(page>>BigInt(sw*group),pw,j+1);
      const pair=[field(page,sw,j),(page>>(BigInt(wordOffset)+left))&maskBits(Number(right-left))];
      if(pair[0] !== (lengths[i+j]??0n) || pair[1] !== (words[i+j]??0n))throw Error("reconstructed row block differs");
      checked++;
    }
  }
  let start=source.indexOf("private def "+(physical?"blockLengthData":"blockSizes")+" : ℕ"),end=source.indexOf("private def baseData : ℕ",start);
  if(start<0||end<=start)throw Error("unknown row source interface");
  const decoder=table("rowDataPage",pages)+"private def rowBlock (i : ℕ) : ℕ × ℕ :=\n"+
    "  let packed := rowDataPage (i/"+group+")\n  let slot := i%"+group+"\n"+
    "  let offsets := packed >>> "+sw*group+"\n"+
    "  let first := (offsets >>> ("+pw+"*slot)) &&& "+maskBits(pw)+"\n"+
    "  let past := (offsets >>> ("+pw+"*(slot+1))) &&& "+maskBits(pw)+"\n"+
    "  ((packed >>> ("+sw+"*slot)) &&& "+maskBits(sw)+",\n"+
    "    (packed >>> ("+wordOffset+"+first)) &&& ((1 <<< (past-first))-1))\n\n";
  let text=source.slice(0,start)+decoder+source.slice(end);
  const uniform=[];
  const pattern=/private def (\w+)Data : ℕ := (0x[0-9a-f]+)\n\nprivate def \1 \(i : ℕ\) : ℕ :=\n  \(\1Data >>> \((\d+)\*i\)\) (%|&&&) (0x[0-9a-f]+|\d+)\n\n/g;
  text=text.replace(pattern,(entry,name,hex,w,operation,modulus)=>{
    const width=Number(w),data=BigInt(hex);
    if((operation==="%"?BigInt(modulus)-1n:BigInt(modulus))!==maskBits(width))throw Error("unknown numeric field");
    if(bitWidth(data)<=targetBits*2)return entry;
    const stride=2**Math.max(0,Math.floor(Math.log2(targetBits/width)));
    const values=Math.ceil(bitWidth(data)/width),chunks=[];
    for(let i=0;i<values;i+=stride)chunks.push(field(data,stride*width,i/stride));
    for(let i=0;i<values+stride;i++)if(field(chunks[Math.floor(i/stride)]??0n,width,i%stride)!==field(data,width,i))throw Error("uniform field differs");
    uniform.push({name,width,stride,values,pages:chunks.length});
    return table(name+"Page",chunks)+"private def "+name+" (i : ℕ) : ℕ :=\n  ("+name+"Page (i/"+stride+") >>> ("+width+"*(i%"+stride+"))) &&& "+maskBits(width)+"\n\n";
  });
  if(!text.includes("private def rowBlock")||text.includes("private def blockData : ℕ"))throw Error("old lookup still present");
  return {source:text,record:{rows:total,blocks,checked_blocks:checked,row_pages:pages.length,uniform,
    largest_original_literal_bits:bitWidth(v),largest_row_page_bits:Math.max(...pages.map(bitWidth))}};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [input, destination, manifestFile, distanceText] = process.argv.slice(2);
  const distance = Number(distanceText);
  if (!manifestFile || !Number.isInteger(distance) || distance < 2 || distance > 9) {
    throw Error("expected the original source, output, source manifest and marked distance");
  }
  const original = readFileSync(input, "utf8");
  const manifest = JSON.parse(readFileSync(manifestFile, "utf8"));
  const expected = manifest.targets.find(row => row.distance === distance);
  const sha = raw => createHash("sha256").update(raw, "utf8").digest("hex");
  if (!expected || sha(original) !== expected.original_sha256) throw Error("original graph source differs");
  const {source, record} = clusterTables(original);
  if (sha(source) !== expected.sha256 || Buffer.byteLength(source) !== expected.bytes ||
      record.rows !== expected.rows || record.blocks !== expected.lookup.blocks ||
      record.row_pages !== expected.lookup.row_pages) throw Error("reconstructed proof source differs");
  writeFileSync(destination, source, "utf8");
  console.log(JSON.stringify({ distance, source_sha256: expected.sha256, ...record }));
}
