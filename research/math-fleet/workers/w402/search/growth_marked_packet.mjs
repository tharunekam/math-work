/** Emit compact geometric cases from the fully enumerated deletion and degree certificates. */
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { join, dirname } from "node:path";
import { createHash } from "node:crypto";
import { emitDistance, graphTarget } from "./marked_budget_packet.mjs";

function replaceImport(source, parent) {
  return source.replace(/^import OMAReductions\.[^\n]+/,"import "+parent.replace("OMA.","OMAReductions."));
}

function normalizeBlocks(source, distance) {
  const boundary=source.indexOf("namespace Erdos64BoundedCycles.GrowthDistance"+distance+"\n");
  const start=source.indexOf("private def blockLengthData : ℕ",boundary);
  const stop=source.indexOf("\n\n",source.indexOf("private def rowBlock ",start));
  if(boundary<0||start<boundary||stop<start)throw Error("missing growth row table");
  const input=source.slice(start,stop);
  function table(name) {
    const value=input.match(new RegExp("private def "+name+"Data : ℕ := (0x[0-9a-f]+)"))[1];
    const block=input.match(new RegExp("private def "+name+" \\(i : ℕ\\) : ℕ :=\\n  \\("+name+"Data >>> \\((\\d+)\\*i\\)\\) &&& (\\d+)"));
    const width=Number(block[1]), modulus=(1n<<BigInt(width));
    if(modulus-1n!==BigInt(block[2]))throw Error("wrong table mask");
    return {value,width,modulus:"0x"+modulus.toString(16)};
  }
  const sizes=table("blockLength"), offsets=table("blockStart");
  const data=input.match(/private def blockData : ℕ := (0x[0-9a-f]+)/)[1];
  const code="private def blockSizes : ℕ := "+sizes.value+"\n\n"+
    "private def blockOffsets : ℕ := "+offsets.value+"\n\n"+
    "private def blockData : ℕ := "+data+"\n\n"+
    "private def rowBlock (i : ℕ) : ℕ × ℕ :=\n"+
    "  let first := (blockOffsets >>> ("+offsets.width+"*i)) % "+offsets.modulus+"\n"+
    "  let next := (blockOffsets >>> ("+offsets.width+"*(i+1))) % "+offsets.modulus+"\n"+
    "  ((blockSizes >>> ("+sizes.width+"*i)) % "+sizes.modulus+",\n"+
    "    (blockData >>> first) % (2^(next-first)))";
  return source.slice(0,start)+code+source.slice(stop);
}

function distancePremises(root,d) {
  const at=root.indexOf("def H1 : Prop :=\n  "),first=at+"def H1 : Prop :=\n  ".length;
  const last=root.indexOf("    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G\n",first);
  if(at<0||last<first)throw Error("missing original strengthened graph statement");
  const premises=root.slice(first,last);
  if(!premises.includes("G.dist a b = 5")||!premises.includes("Fintype.card X < Fintype.card V"))throw Error("strengthened target differs");
  return premises.replace("G.dist a b = 5",d===9?"9 ≤ G.dist a b":"G.dist a b = "+d);
}

function farReduction(outer, path) {
  const {stem,parent,last}=graphTarget(path),ns="OMA.R_"+stem.replaceAll(".","_")+"_R1";
  const paths=Array.from({length:4},(_,i)=>"proofs/"+stem+".R1.H"+(i+1)+".lean");
  let text="import "+parent.replace("OMA.","OMAReductions.")+"\n\nnamespace "+ns+"\n\nopen SimpleGraph\n\n";
  for(let d=6;d<=9;d++) {
    text+="/-- The two marked vertices are at distance "+(d===9?"at least nine":d)+". -/\n"+
      "def H"+(d-5)+" : Prop :=\n  "+distancePremises(outer,d)+"    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G\n\n";
  }
  const args=" cap floor ordinary atA atB near independent smaller";
  text+="theorem main : H1 → H2 → H3 → H4 → "+parent+"."+last+" := by\n"+
    "  intro six seven eight far V _ G _ a b conn lower"+args+"\n";
  for(const [i,word] of ["six","seven","eight"].entries()){
    text+="  by_cases selected"+i+" : G.dist a b = "+(i+6)+"\n"+
      "  · exact "+word+" V G a b conn selected"+i+args+"\n";
  }
  text+="  exact far V G a b conn (by omega)"+args+"\n\nend "+ns+"\n";
  return {path:"reductions/"+stem+".R1.lean",text,paths};
}

function exactFarSource(family, common, distance, path) {
  const first=family.indexOf("namespace Erdos64BoundedCycles.GrowthDistance6\n");
  const name="Erdos64BoundedCycles.GrowthDistance"+distance;
  const start=family.indexOf("namespace "+name+"\n"),endMarker="end "+name+"\n",end=family.indexOf(endMarker,start);
  if(first<0||start<first||end<start)throw Error("unavailable certified distance");
  const {parent,last}=graphTarget(path);
  const pre=replaceImport(distance===9?family.slice(0,first):common,parent);
  let proof="\ntheorem OMA.solution : "+parent+"."+last+" := by\n"+
    "  intro V _ G _ a b conn distance cap floor ordinary atA atB near independent smaller\n";
  if(distance===9) {
    proof+="  by_cases far : 10 ≤ G.dist a b\n"+
      "  · exact W402.long_mark_distance G conn far cap floor ordinary\n"+
      "  exact "+name+".complete G conn (by omega) cap floor ordinary atA atB near independent smaller\n";
  } else {
    proof+="  exact "+name+".complete G conn distance cap floor ordinary atA atB near independent smaller\n";
  }
  return pre+family.slice(start,end+endMarker.length)+proof;
}

function makeGrowthCases(original,manifest,plans,kernel,bridge,write,digest) {
  for(const i of [0,1]) write(manifest.files[i].path,original[i],{role:"original reduction"});
  const far=farReduction(original[1],manifest.files[6].path);
  write(far.path,far.text,{role:"distance reduction"});
  const begin=original[5].indexOf("namespace Erdos64BoundedCycles.GrowthDistance5\n");
  if(begin<0)throw Error("shared growth semantics are absent");
  const shared=original[5].slice(0,begin).replace(/\/-! [^\n]+ -\//,"/-! Finite geometric certificates for the marked graph theorem. -/");
  for(let d=2;d<=9;d++) {
    const plan=plans[d],path=d<=5?manifest.files[d].path:far.paths[d-6];
    if(d!==plan.distance||plan.maximum>1200)throw Error("incorrect bounded geometric case");
    const source=d<=5?original[d]:exactFarSource(original[6],shared,d,path);
    if(plan.splits.length){
      emitDistance(normalizeBlocks(source,d),path,plan,kernel,write,digest,
        {bridge,premises:distancePremises(original[1],d)});
    } else {
      write(path,source,{role:d===9?"distance at least nine":"whole exact distance",distance:d,rows:plan.rows});
    }
  }
}

function main(worker,out) {
  const read=relative=>readFileSync(join(worker,relative),"utf8");
  const digest=text=>createHash("sha256").update(text).digest("hex");
  const manifest=JSON.parse(read("checker/self-contained-packet.json"));
  const plans=JSON.parse(read("checker/growth-geometric-plans.json"));
  const original=manifest.files.map(f=>{
    const text=read(f.source);if(digest(text)!==f.sha256||Buffer.byteLength(text)!==f.bytes)throw Error("unverified source "+f.path);
    return text;
  });
  const files=[],seen=new Set();
  function write(path,source,metadata) {
    const bytes=Buffer.byteLength(source);
    if(seen.has(path)||bytes>512*1024||/\b(?:sorry|admit|native_decide)\b/.test(source))throw Error("unclean file "+path);
    seen.add(path);
    const dest=join(out,"files",path);mkdirSync(dirname(dest),{recursive:true});writeFileSync(dest,source);
    files.push({path,bytes,sha256:digest(source),...metadata});
  }
  makeGrowthCases(original,manifest,plans,read("conditional/ConditionalRows.lean"),
    read("conditional/GrowthMarkedRows.lean"),write,digest);
  const hashes=files.map(f=>f.sha256+"  "+f.path+"\n").join("");
  if(hashes!==read("checker/growth-geometric-sha256.txt"))throw Error("generated sources differ from independent complete replay");
  const result={canonical:manifest.canonical,parent_path:manifest.parent_path,parent_blob:manifest.parent_blob,
    checked_paths:manifest.checked_paths,files,rows:12272,positive_extensions:194270,
    maximum:Math.max(...Object.values(plans).map(p=>p.maximum))};
  writeFileSync(join(out,"manifest.json"),JSON.stringify(result,null,2)+"\n");
  writeFileSync(join(out,"sha256.txt"),hashes);
  const pilot=files.filter(f=>f.distance===5&&f.rows).sort((x,y)=>y.rows-x.rows)[0];
  writeFileSync(join(out,"pilot.txt"),pilot.path+"\n");
  console.log("W402_GROWTH_GEOMETRY "+JSON.stringify({files:files.length,maximum:result.maximum,pilot:pilot.path,pilot_rows:pilot.rows}));
}

const args=process.argv.slice(2);
if(args.length!==2)throw Error("expected worker repository and destination");
main(...args);
