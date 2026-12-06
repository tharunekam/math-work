/** Factor each immutable packed table into its common reduction, keeping every diagram and row value. */
import {createHash} from "node:crypto";
import {mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync} from "node:fs";
import {dirname, join} from "node:path";
import {tmpdir} from "node:os";
import {execFileSync} from "node:child_process";

function shareTables(distance, original, digest, byteLength) {
  const files=original.map(f=>({...f})), root=files[0], leaves=files.filter(f=>f.kind==="proof");
  if(root.kind!=="reduction"||leaves.length<2)throw Error("expected a proper marked partition");
  const namespace=distance<5?"Erdos64Near"+distance: "Erdos64ShellCycles";
  if(distance>=5){
    const marker="namespace "+namespace+".ShellDistance"+distance+"Region";
    const first=leaves[0].source, begin=first.indexOf("\n")+1, end=first.indexOf(marker);
    if(end<begin||!first.slice(begin,end).includes("theorem shell_search_from_marked_row"))throw Error("shared shell proof is missing");
    const helper=first.slice(begin,end);
    for(const leaf of leaves){
      const a=leaf.source.indexOf("\n")+1,b=leaf.source.indexOf(marker);
      if(leaf.source.slice(a,b)!==helper)throw Error("two supposedly shared kernel sources differ");
      leaf.source=leaf.source.slice(0,a)+"\n"+leaf.source.slice(b);
    }
    const at=root.source.indexOf("\n")+1;
    root.source=root.source.slice(0,at)+helper+root.source.slice(at);
  }
  const literals=source=>new Map([...source.matchAll(/^private def (\w+Data) : ℕ := (0x[0-9a-f]+)\n/gm)].map(m=>[m[1],m[2]]));
  const bank=literals(leaves[0].source);
  if(bank.size<16)throw Error("original packed graph tables are incomplete");
  for(const leaf of leaves){
    const own=literals(leaf.source);
    if(own.size!==bank.size||[...bank].some(([name,val])=>own.get(name)!==val))throw Error("graph tables differ between leaves");
  }
  const shared="Erdos64MarkedTables.Distance"+distance;
  const moduleHead="namespace "+shared+"\n\n", moduleEnd="end "+shared+"\n\n";
  let space=524288-byteLength(root.source+moduleHead+moduleEnd)-256;
  const moved=new Set(), defs=[];
  for(const [name,value] of [...bank].sort((a,b)=>b[1].length-a[1].length||(a[0]<b[0]?-1:a[0]>b[0]?1:0))){
    const decl="def "+name+" : ℕ := "+value+"\n\n", size=byteLength(decl);
    if(size<=space){moved.add(name);defs.push(decl);space-=size;}
  }
  if(!moved.size)throw Error("no common numeric tables fit");
  const cut=root.source.indexOf("namespace OMA.R_");
  if(cut<0)throw Error("registered reduction namespace missing");
  root.source=root.source.slice(0,cut)+moduleHead+defs.join("")+moduleEnd+root.source.slice(cut);
  for(const leaf of leaves){
    const hit=new Set();
    leaf.source=leaf.source.replace(/^private def (\w+Data) : ℕ := 0x[0-9a-f]+\n\n/gm,(all,name)=>{
      if(!moved.has(name))return all;
      hit.add(name);return "";
    });
    if(hit.size!==moved.size)throw Error("incomplete graph table relocation");
    const at=leaf.source.indexOf("open SimpleGraph\n");
    if(at<0)throw Error("missing finite graph scope");
    leaf.source=leaf.source.slice(0,at)+"open "+shared+"\n"+leaf.source.slice(at);
  }
  for(const f of files){
    if(distance>=5)f.source=f.source.replaceAll("W402Shell","Erdos64ShellSearch"+distance)
      .replaceAll("Erdos64ShellCycles","Erdos64ShellCycles"+distance);
    f.bytes=byteLength(f.source);
    if(f.bytes>524288)throw Error("relocated source exceeds the official limit");
    f.sha256=digest(f.source);
  }
  const sum=a=>a.reduce((n,f)=>n+f.bytes,0);
  return {files,receipt:{distance,originalBytes:sum(original),publishedBytes:sum(files),commonTables:moved.size,
    originalTables:bank.size,largestProofBytes:Math.max(...leaves.map(f=>f.bytes)),rootBytes:root.bytes}};
}

const [worker,out] = process.argv.slice(2);
if(!worker||!out)throw Error("usage: share_marked_tables.mjs WORKER OUTPUT");
const read = p => readFileSync(join(worker,p),"utf8");
const hash = s => createHash("sha256").update(s,"utf8").digest("hex");
const bytes = s => Buffer.byteLength(s,"utf8");
const records=["near","shell"].flatMap(kind=>JSON.parse(read("checker/"+kind+"-geometric-files.json")).files);
const expected=JSON.parse(read("checker/shared-geometric-files.json"));
const scratch=mkdtempSync(join(tmpdir(),"w402-graph-partitions-"));
try {
  for(const family of ["near","shell"])
    execFileSync(process.execPath,[join(worker,"search","build_compact_"+family+"_parts.mjs"),worker,scratch],{stdio:"inherit"});
  const files=[], receipts=[];
  for(const distance of [2,3,4,5,6]){
    const original=records.filter(r=>r.distance===distance).map(r=>{
      const source=readFileSync(join(scratch,r.path),"utf8");
      if(hash(source)!==r.sha256||bytes(source)!==r.bytes)throw Error("unrecognized original source "+r.path);
      return {...r,source};
    });
    const checked=shareTables(distance,original,hash,bytes);
    receipts.push(checked.receipt);
    for(const {source,...meta} of checked.files){
      const target=join(out,meta.path);
      mkdirSync(dirname(target),{recursive:true});
      writeFileSync(target,source,"utf8");
      files.push(meta);
    }
  }
  if(JSON.stringify(files)!==JSON.stringify(expected.files)||JSON.stringify(receipts)!==JSON.stringify(expected.partitions))
    throw Error("factored proofs differ from the original, independently recorded sources");
  console.log(JSON.stringify({files:files.length,partitions:receipts}));
} finally {
  rmSync(scratch,{recursive:true,force:true});
}
