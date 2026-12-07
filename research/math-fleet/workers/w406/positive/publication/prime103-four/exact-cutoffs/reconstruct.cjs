"use strict";

function replayCutoffs(lib,packet,meta,rec) {
 const reader=new lib.DegreeReader(packet,meta);
 [reader.bit,reader.byte,reader.index,reader.next]=rec.start;
 const stack=[[rec.root,0]],signal=[];let states=0,terminal=0;const freq={};
 while(stack.length){const [st,prev]=stack.pop(),w=reader.step(st,prev);states++;
  if(!lib.check(st,w))throw Error("Invalid W114 node "+JSON.stringify(st));
  if(w.terminal){terminal++;continue;}
  let symbol;if(BigInt(w.z)===BigInt(st.b)+1n)symbol="b";else if(BigInt(w.z)===BigInt(prev))symbol="p";else if(BigInt(w.z)===BigInt(w.H))symbol="h";else symbol=String(w.z);
  signal.push(symbol);freq[symbol]=(freq[symbol]??0)+1;
  for(let i=w.children.length;i-->0;)stack.push([w.children[i],w.z]);
 }
 if(states!==rec.states||reader.position().join()!==rec.stop.join()||signal.length!==rec.stop[2]-rec.start[2])throw Error("Incomplete original region");
 return {signal,freq,terminal,states,cursor:reader.position()};
}

function literalCutoffs(src,signal,frequency,record) {
 const fixed=16, size=256;
 const originals=["b","p","h"], all=Object.keys(frequency).filter(s=>!originals.includes(s));
 all.sort((a,b)=>frequency[b]-frequency[a]||(BigInt(a)<BigInt(b)?-1:1));
 const head=all.slice(0,fixed-originals.length), tail=all.slice(fixed-originals.length).sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
 const dict=originals.concat(head,tail),ids=new Map(dict.map((s,i)=>[s,i])),globalWidth=BigInt(Math.ceil(Math.log2(dict.length)));
 function pack(vals,width){let x=0n;for(let j=vals.length-1;j>=0;j--)x=(x<<BigInt(width))|BigInt(vals[j]);return x;}
 const codes=[],palettes=[],widths=[];
 for(let begin=0;begin<signal.length;begin+=size){
  const data=signal.slice(begin,begin+size).map(k=>ids.get(k)), local=new Map(), values=[];
  const indexes=data.map(x=>{if(x<fixed)return x;if(!local.has(x)){local.set(x,fixed+values.length);values.push(x);}return local.get(x);});
  const w=Math.ceil(Math.log2(fixed+values.length));widths.push(w);codes.push(pack(indexes,w));palettes.push(pack(values,globalWidth));
 }
 const mask=w=>(1n<<BigInt(w))-1n, get=(word,i,w)=>Number((word>>BigInt(i*w))&mask(w));
 for(let i=0;i<signal.length;i++){const b=i>>8,w=widths[b],local=get(codes[b],i%256,w);const g=local<fixed?local:get(palettes[b],local-fixed,Number(globalWidth));
  if(dict[g]!==signal[i])throw Error("Not the original cutoff at "+i);}
 const values=dict.slice(3).map(BigInt);
 const bits=x=>x===0n?0:x.toString(2).length;
 function dictionary(n){
  const ms=[],ds=[];
  for(let i=0;i<values.length;i+=n){
    const v=values.slice(i,i+n),lo=v.reduce((a,b)=>a<b?a:b),diff=v.map(x=>x-lo);
    let mix=diff.reduce((a,b)=>a|b,0n),shift=0;
    if(mix!==0n)while((mix&1n)===0n){shift++;mix>>=1n;}
    const width=bits(mix);if(width>255||shift>255)throw Error("Unexpected price width");
    ms.push((lo<<16n)|(BigInt(width)<<8n)|BigInt(shift));ds.push(pack(diff.map(x=>x>>BigInt(shift)),width));
    for(let j=0;j<v.length;j++){const reconstructed=(ms.at(-1)>>16n)+(((ds.at(-1)>>BigInt(j*width))&mask(width))<<BigInt(shift));if(reconstructed!==v[j])throw Error("Incorrect exact cutoff reconstruction");}
  }
  return {n,ms,ds};
 }
 function numbers(name,xs){const rows=[];for(let i=0;i<xs.length;i+=8)rows.push("  "+xs.slice(i,i+8).map(x=>x===0n?"0":"0x"+x.toString(16)).join(","));return "private def "+name+" : Array ℕ := #[\n"+rows.join(",\n")+"]\n";}
 function render(d){
  const data=numbers("cutCodes",codes)+"\n"+numbers("cutPalettes",palettes)+"\n"+numbers("cutBases",d.ms)+"\n"+numbers("cutDifferences",d.ds);
  return "/-- Exact registered cutoffs, indexed by original preorder price row. -/\n"+data+"\nprivate def cutWidths : ℕ := 0x"+pack(widths,4).toString(16)+"\n\n"+
   "private def recordedCutoff (i b H prior : ℕ) : ℕ :=\n"+
   "  let atRow := i-"+record.start[2]+"\n  let pg := atRow/256\n  let w := (cutWidths >>> (4*pg)) &&& 15\n"+
   "  let code := (((cutCodes[pg]?).getD 0) >>> (w*(atRow%256))) &&& ((1<<<w)-1)\n"+
   "  let g := if code<"+fixed+" then code else ((((cutPalettes[pg]?).getD 0) >>> ("+globalWidth+"*(code-"+fixed+"))) &&& "+mask(globalWidth)+")\n"+
   "  if g=0 then b+1 else if g=1 then prior else if g=2 then H else\n"+
   "    let j := g-3\n    let page := j/"+d.n+"\n    let m := (cutBases[page]?).getD 0\n    let width := (m>>>8) &&& 255\n"+
   "    let offset := (((cutDifferences[page]?).getD 0) >>> ((j%"+d.n+")*width)) &&& ((1<<<width)-1)\n    (m>>>16) + (offset <<< (m &&& 255))\n\n";
 }
 const choices=[8,16,32,64].map(dictionary).map(d=>[d.n,render(d)]).sort((a,b)=>a[1].length-b[1].length);const [block,body]=choices[0];
 const a=src.indexOf("/-- Original per-row cutoff symbols"),b=src.indexOf("/-- Recover one numerical witness",a);
 if(a<0||b<a)throw Error("Original direct price tags absent");
 let source=src.slice(0,a)+body+src.slice(b);
 const old="  let tag := originalTag pos.index\n  let z := if tag=0 then b+1 else if tag=1 then H else if tag=2 then parentZ\n    else cutoffAfter b c H (tag-2) xs\n  let selected := priceAt z";
 if(source.split(old).length!==2)throw Error("Could not find the unique cutoff lookup");
 source=source.replace(old,"  let selected := priceAt (recordedCutoff pos.index b H parentZ)");
 return {source,stats:{rows:signal.length,distinct_codes:dict.length,distinct_literal_cutoffs:all.length,row_pages:codes.length,local_palette_common:fixed,cutoff_dictionary_block:block,dict_width:Number(globalWidth),single_price_construction:true,no_candidate_primality_search_for_cutoff:true,values_match_every_original_row:true}};
}

const fs = require("node:fs"), path = require("node:path"), crypto = require("node:crypto");
const [originals, recordsFile, indexedFolder, destination] = process.argv.slice(2);
const sha = content => crypto.createHash("sha256").update(content).digest("hex");
const pins = {
  "47-degree-replay.cjs": "1dc06a71a686b4da3dedd57f8e8f75af1f24000f2cef66377b02678a4f9e1df2",
  "high47.cjs": "42b80695b7cea71a9ee3cf522b8afc39c8e0b63b8c7be9bf9a4f6c08844541de",
  "high_horizon.cjs": "ba4276118f529000e399ced3e9ac255a0a39ce75efa765319524ad05e400e3c9",
  "linear_prices.cjs": "ee62cafe0e59a5fbed0263fa309d118a4a31576f00bd7304e292666ec7f3b50e",
  "47-degree-v2.lean": "e3b9c03872163b1f0422e374c2ff35678a452b8770370b7477c9442b83eef660",
  "47-degree-v2-cursors.json": "fe4561d99fa9ace3cdf71dda9ea6f2f5537cdd4c5e9b07bbe6dd07c9fa1a1c58"
};
for (const [name, digest] of Object.entries(pins)) {
 if (sha(fs.readFileSync(path.join(originals,name))) !== digest) throw Error("Original W114 input changed: "+name);
}
const {DegreeReader} = require(path.resolve(originals,"47-degree-replay.cjs"));
const {check} = require(path.resolve(originals,"high47.cjs"));
const meta=JSON.parse(fs.readFileSync(path.join(originals,"47-degree-v2-cursors.json")));
const packet=fs.readFileSync(path.join(originals,"47-degree-v2.lean"),"utf8");
const records=JSON.parse(fs.readFileSync(recordsFile));
fs.mkdirSync(destination,{recursive:true});
for (const record of records) {
 const matches=fs.readdirSync(indexedFolder).filter(n=>n.endsWith(".H"+record.child+".lean"));
 if(matches.length!==1)throw Error("Expected one original registered child");
 const source=fs.readFileSync(path.join(indexedFolder,matches[0]),"utf8");
 const data=replayCutoffs({DegreeReader,check},packet,meta,record);
 const tagData=source.match(/private def tags : Array ℕ := #\[([\s\S]*?)\]/)[1].split(",").map(s=>BigInt(s.trim()));
 for(let i=0;i<data.signal.length;i++){
  const tag=Number((tagData[i>>8]>>BigInt(6*(i%256)))&63n),s=data.signal[i];
  if((tag===0)!==(s==="b")||(tag===1)!==(s==="h")||(tag===2)!==(s==="p"))throw Error("Original cutoff form changed at "+i);
 }
 const result=literalCutoffs(source,data.signal,data.freq,record);
 if(Buffer.byteLength(result.source)>524288)throw Error("Over the stock source limit");
 fs.writeFileSync(path.join(destination,matches[0]),result.source);
 process.stdout.write(JSON.stringify({...result.stats,states:data.states,terminals:data.terminal,end:data.cursor,bytes:Buffer.byteLength(result.source),sha256:sha(result.source)})+"\n");
}
