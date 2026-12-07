"use strict";

function originalTags(src,rec) {
 const packet=src.match(/private def packet : Packet :=\n\s*⟨([\s\S]*?),\s*(\d+),\s*⟨\[([^\]]+)\],\s*#\[([^\]]+)\]\s*⟩⟩/);
 if(!packet)throw Error("Original sparse packet and Huffman alphabet not found");
 const tokens=packet[1].match(/\([BW]|0x[\da-f]+|0|\)|,/g);
 let i=0;
 function tree(){
   const token=tokens[i++];let v;
   if(token==="(B")v=[tree(),tree()];else if(token==="(W")v=BigInt(tokens[i++]);else throw Error("Unexpected byte-tree token "+token);
   if(tokens[i++]!==")")throw Error("Unclosed byte tree");return v;
 }
 const cuts=tree();if(tokens[i++]!==",")throw Error("First byte tree has extra input");const sparse=tree();if(i!==tokens.length)throw Error("Extra sparse input");
 function byte(node,offset){let word=(offset/512)|0;while(Array.isArray(node)){node=node[word%2];word=Math.floor(word/2);}return word?0:Number(node>>BigInt(8*(offset%512))&255n);}
 const counts=packet[3].split(",").map(Number),symbols=packet[4].split(",").map(Number);
 let bit=rec.start[0],byteIndex=-1,value=0;const tags=[],hist={};
 for(let row=rec.start[2];row<rec.stop[2];row++){
   let code=0,first=0,start=0,tag;
   for(const count of counts){
     if((bit>>3)!==byteIndex){byteIndex=(bit>>3);value=byte(cuts,byteIndex);}
     code=2*code+((value>>(7-(bit%8)))&1);bit++;
     if(code>=first&&code<first+count){tag=symbols[start+code-first];break;}
     start+=count;first=2*(first+count);
   }
   if(tag===undefined||tag>63)throw Error("Incomplete Huffman code at "+row);
   tags.push(tag);hist[tag]=(hist[tag]??0)+1;
 }
 if(bit!==rec.stop[0])throw Error("The original bit stream did not reach the saved subtree endpoint");
 return {tags,hist,start:rec.start,stop:rec.stop,sparse,byte,sparseBytes:Number(packet[2]),book:[counts,symbols]};
}

function splitRegion(full,leaf,rec,originalTags) {
 const {tags,hist,sparse,byte,sparseBytes,book}=originalTags(leaf,rec);
 const def=(name,s=full)=>{const hit=s.indexOf(name);if(hit<0||s.indexOf(name,hit+name.length)!==-1)throw Error("Expected a single "+name);return hit;};
 const section=full.slice(def("namespace MathFleet.W114.Branch47Upper"),def("end MathFleet.W114.Branch47Upper"));
 const factors=section.match(/private def factors : Array ℕ := #\[(.*?)\]/s)[1].split(",").map(Number);
 const records=new Map();let root;
 for(const m of section.matchAll(/^def a(\d+) := ([CM]) (0x[0-9a-f]+)(.*)$/gm)) {
   let num=BigInt(m[3]);const fields=[];
   while(num){let v=0,scale=1;for(let j=0;j<32;j++){const b=Number(num&255n);num>>=8n;v+=scale*(b%128);if(b<128)break;scale*=128;}fields.push(v);}
   const [level,c,e,n]=fields, xs=fields.slice(4,4+n).map(v=>factors[v]), ctx=fields.slice(4+n);
   const id=Number(m[1]),deps=Array.from(m[4].matchAll(/[PZ] a(\d+)/g),m=>Number(m[1]));
   if(deps.some(d=>!records.has(d)))throw Error("Non-backward certificate reference");
   const position=[0,ctx[1],ctx[2],ctx[3]===0?null:ctx[2]+ctx[3]-1],after=[0,ctx[1]+ctx[4],ctx[2]+ctx[5],ctx[6]===0?null:ctx[2]+ctx[5]+ctx[6]-1];
   records.set(id,{line:m[0],deps,position,after});
   if(m[2]==="M"&&level===rec.root.level&&c===rec.root.c&&2**e===Number(rec.root.D)&&xs.join()===rec.root.X.join()){
     if(root!==undefined)throw Error("Duplicate exact root");root=id;
   }
 }
 if(root===undefined)throw Error("Exact root absent");
 const selected=new Set();
 function descend(id){if(selected.has(id))throw Error("Repeated descendant");selected.add(id);const row=records.get(id);
   if(row.position[1]<rec.start[1]||row.after[1]>rec.stop[1]||row.position[2]<rec.start[2]||row.after[2]>rec.stop[2])throw Error("Certificate reads outside the root packet");
   for(const d of row.deps)descend(d);
 }
 descend(root);const sr=records.get(root);
 if(sr.position.slice(1).join()!==rec.start.slice(1).join()||sr.after.slice(1).join()!==rec.stop.slice(1).join())throw Error("Root cursor mismatch");
 const exactTags=[];
 for(let i=0;i<tags.length;i+=256){let word=0n;for(let j=Math.min(i+256,tags.length)-1;j>=i;j--)word=(word<<6n)+BigInt(tags[j]);exactTags.push(word);}
 for(let i=0;i<tags.length;i++){if(Number(exactTags[i>>8]>>BigInt(6*(i%256))&63n)!==tags[i])throw Error("Re-encoded rank did not match its original Huffman symbol");}
 function numberPages(words){const rows=[];for(let i=0;i<words.length;i+=8)rows.push("  "+words.slice(i,i+8).map(w=>"0x"+w.toString(16)).join(","));return rows.join(",\n");}
 const tagSource="/-- Original per-row cutoff symbols, in preorder, with 256 six-bit entries per word. -/\nprivate def tags : Array ℕ := #[\n"+numberPages(exactTags)+"]\n\nprivate def originalTag (i : ℕ) : ℕ :=\n  let atRow := i - "+rec.start[2]+"\n  let word := (tags[atRow/256]?).getD 0\n  (word >>> (6*(atRow%256))) &&& 63\n\n";
 let src=full.slice(0,def("/- State-dependent certificate for the zero-three descendants of 43 to 61. -/"))+full.slice(def("end MathFleet.W114.SmallForest")+"end MathFleet.W114.SmallForest".length);
 const curImport=src.match(/^import OMAReductions\.[^\n]+/m)[0],targetImport=leaf.match(/^import OMAReductions\.[^\n]+/m)[0];
 src=src.replace(curImport,targetImport);
 const advance=def("/- Advance all supported prime candidates in increasing order.",src);src=src.slice(0,advance)+src.slice(src.indexOf("end MathFleet.W114.Stream47",advance));
 const rank=src.indexOf("/-- Original cutoff symbols grouped into 256-row pages."),row=src.indexOf("/-- Recover one numerical witness",rank);if(rank<0||row<rank)throw Error("Cutoff table region absent");
 src=src.slice(0,rank)+tagSource+src.slice(row);
 const start=src.indexOf("  let rank := recordedRank pos.index"),stop=src.indexOf("  let shorter :=",start);
 if(start<0||stop<start)throw Error("Recovery implementation changed");
 src=src.slice(0,start)+"  let tag := originalTag pos.index\n  let z := if tag=0 then b+1 else if tag=1 then H else if tag=2 then parentZ\n    else cutoffAfter b c H (tag-2) xs\n  let selected := priceAt z\n"+src.slice(stop);
 function serialize(n) {return Array.isArray(n)?"(B "+serialize(n[0])+" "+serialize(n[1])+")":"(W "+(n===0n?"0":"0x"+n.toString(16))+")";}
 const fullPacketSection=full.slice(def("def firstPage : Packet :="),def("end MathFleet.W114.Branch47Data")), first=fullPacketSection.match(/\.word (0x[0-9a-f]+)/)[1];
 const fullText=fullPacketSection.slice(fullPacketSection.indexOf("def packet : Packet :="));const tok=fullText.match(/\(B|\(W|firstPage\.sparse|0x[\da-f]+|(?<=\(W )0|\)/g);let pointer=0;
 function fullTree(){const sym=tok[pointer++];if(sym==="firstPage.sparse")return BigInt(first);let v;if(sym==="(B")v=[fullTree(),fullTree()];else if(sym==="(W")v=BigInt(tok[pointer++]);else throw Error("Invalid full exceptions tree");if(tok[pointer++]!==")")throw Error("Invalid full tree close");return v;}
 const complete=fullTree();let compared=0;for(let i=rec.start[1];i<rec.stop[1]+2;i++){if(byte(complete,i)!==byte(sparse,i))throw Error("Original and replacement sparse streams differ");compared++;}
 const A=src.indexOf("def firstPage : Packet :="),B=src.indexOf("end MathFleet.W114.Branch47Data",A);
 src=src.slice(0,A)+"def packet : Packet :=\n  ⟨.word 0, "+serialize(sparse)+", "+sparseBytes+", ⟨["+book[0].join(",")+"], #["+book[1].join(",")+"]⟩⟩\n\n"+src.slice(B);
 const marker=src.indexOf("namespace Checks",src.indexOf("namespace MathFleet.W114.Branch47Upper")),stub=src.slice(0,marker)+"namespace Checks\nnoncomputable section\n";
 const rows=Array.from(records).filter(([id])=>selected.has(id)).map(([,v])=>v.line).join("\n");
 const leafTail=leaf.slice(leaf.indexOf("theorem witness : MathFleet.W114.HasWitness"),leaf.indexOf("end MathFleet.W406.StreamSubtree")).replace(/\(P a\d+\)\.proof/,"(P Checks.a"+root+").proof").replace(/\nend\n\n$/,"\n");
 const final=leaf.slice(leaf.indexOf("theorem OMA.solution :")).replace("MathFleet.W406.StreamSubtree.witness","MathFleet.W114.Branch47Upper.witness");
 const out=stub+rows+"\nend\nend Checks\n\n"+leafTail+"\nend MathFleet.W114.Branch47Upper\n\n"+final;
 return {source:out,report:{root:rec.root,root_checkpoint:root,source_inputs:rec.git_blob,previous_groups:rec.typed_chunks,new_groups:selected.size,backward_cut_edges:selected.size-1,states:rec.states,priced_rows:tags.length,tag_histogram:hist,bit_start:rec.start[0],bit_end:rec.stop[0],stream_start:rec.start.slice(1),stream_stop:rec.stop.slice(1),original_sparse_bytes_compared:compared,exact_pages:exactTags.length,maximum_tag:Math.max(...Object.keys(hist).map(Number)),eliminated_price_trials:true}};
}

const fs = require("node:fs"), path = require("node:path"), crypto = require("node:crypto");
function digest(text) {return crypto.createHash("sha256").update(text).digest("hex");}
const [fullPath, originalRecords, originalFolder, targetFolder] = process.argv.slice(2);
const full = fs.readFileSync(fullPath, "utf8"), records = JSON.parse(fs.readFileSync(originalRecords,"utf8"));
if (digest(full) !== "78c5ea54d879aa166a8e5a7a50055e044f6849d0e3133f9fbf8b5139eea0b5fb") throw Error("Unrecognized original fully replayed price and successor forest");
fs.mkdirSync(targetFolder,{recursive:true});
const reports=[];
for (const rec of records) {
 const names=fs.readdirSync(originalFolder).filter(name=>name.endsWith(".H"+rec.child+".lean"));
 if(names.length!==1)throw Error("Expected one original source for the selected case");
 const leaf=fs.readFileSync(path.join(originalFolder,names[0]),"utf8");
 if(digest(leaf)!==rec.sha256)throw Error("Original source digest mismatch");
 const result=splitRegion(full,leaf,rec,originalTags);
 if(Buffer.byteLength(result.source)>524288||/^\s*(?:axiom|sorry|admit)\b/m.test(result.source)||/\bnative_decide\b/.test(result.source))throw Error("Stock limits or assumptions changed");
 fs.writeFileSync(path.join(targetFolder,names[0]),result.source);
 reports.push({...result.report,bytes:Buffer.byteLength(result.source),sha256:digest(result.source)});
}
fs.writeFileSync(path.join(path.dirname(targetFolder),"verified-projection.json"),JSON.stringify(reports,null,2)+"\n");
