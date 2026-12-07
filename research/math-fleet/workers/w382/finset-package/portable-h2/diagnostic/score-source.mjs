/** Rebuild the score-only standalone and split the physical and numerical obligations at their declarations. */
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";
const [original,lab,out]=process.argv.slice(2);
const read=p=>readFileSync(p,"utf8");
const clean=s=>s.replace(/^import [^\n]*\n/gm,"").replace(/^#print axioms [^\n]*\n/gm,"").trim();
const hash=s=>createHash("sha256").update(s).digest("hex");
const fixed=read(original);
if(hash(fixed)!=="b4911216d3951a6f0a177940a96a12321ab7623421b45549b8ee3f507b7b5de6")throw Error("Wrong incremental source");
const names=["WindowPlanes","LocalPlanes","ScoreRows","ScoreLookup","PlanePacking","IncrementalScore"];
const body=Object.fromEntries(names.map(n=>[n,clean(read(join(lab,n+".lean")))]));
const old=clean(read(join(lab,"IncrementalTwelve.lean")));
if(fixed.split(old+"\n\n").length!==2)throw Error("Original incremental body mismatch");
let candidate=fixed.replace(old+"\n\n","").replace("\nnamespace Erdos142Interval90.PackedLeft\n",
 "\n"+names.map(n=>body[n]).join("\n\n")+"\n\nnamespace Erdos142Interval90.PackedLeft\n").replaceAll("IncrementalTwelve.good","IncrementalScore.good");
if(hash(candidate)!=="0ab7afdb57a28d43312e7a1965b4ade1b8b449d5ccef6b5a8f28b938fe350e07")throw Error("Score-only source hash mismatch");
mkdirSync(out,{recursive:true});
const write=(name,s)=>writeFileSync(join(out,name+".lean"),s);
function module(name,deps,s,theorem){
 write(name,deps.map(d=>"import "+d).join("\n")+"\n\nnamespace OMA.Erdos142P22\n\n"+s.trim()+"\n"+
   (theorem?"\n#print axioms "+theorem+"\n":"")+"\nend OMA.Erdos142P22\n");
}
module("H2WindowPlanes",["H2Ranks"],body.WindowPlanes,"Erdos142Interval90.WindowPlanes.assemble_get");
module("H2LocalPlanes",["H2WindowPlanes","H2Right"],body.LocalPlanes,"Erdos142Interval90.WindowPlanes.local_value");
module("H2ScoreRows",["Std"],body.ScoreRows);
module("H2ScoreLookup",["H2LocalPlanes","H2ScoreRows"],body.ScoreLookup,"Erdos142Interval90.ScoreLookup.result_value");
const pack=body.PlanePacking,prefix=pack.slice(0,pack.indexOf("def domain")),end="end Erdos142Interval90.PlanePacking";
const near=pack.lastIndexOf("set_option maxRecDepth",pack.indexOf("theorem near_covered"));
const far=pack.lastIndexOf("set_option maxRecDepth",pack.indexOf("theorem far_covered"));
const finish=pack.indexOf("def packs (board");
if(!(near>0&&near<far&&far<finish))throw Error("Packed declaration order");
module("H2PlaneCore",["H2ScoreLookup"],pack.slice(0,near)+end,"Erdos142Interval90.PlanePacking.local_bound");
module("H2PlaneNear",["H2PlaneCore"],prefix+pack.slice(near,far)+end,"Erdos142Interval90.PlanePacking.near_covered");
module("H2PlaneFar",["H2PlaneCore"],prefix+pack.slice(far,finish)+end,"Erdos142Interval90.PlanePacking.far_covered");
module("H2PlanePacking",["H2PlaneNear","H2PlaneFar"],prefix+pack.slice(finish),"Erdos142Interval90.PlanePacking.packed");
module("H2PlanePropagation",["H2PlanePacking"],body.IncrementalScore,"Erdos142Interval90.IncrementalScore.good_sound");
const p=clean(read(join(lab,"IncrementalTwelvePilot.lean"))).replaceAll("IncrementalTwelve","IncrementalScore");
module("H2PlanePilot",["H2PlanePropagation"],p,"Erdos142Interval90.IncrementalScore.pilot");
const visit=candidate.lastIndexOf("namespace Erdos142Interval90.PackedLeft\n",candidate.indexOf("abbrev caps"));
const full=candidate.indexOf("namespace Erdos142Interval90.PackedLeft.Full");
module("H2PlaneVisit",["H2Filters","H2PlanePropagation"],candidate.slice(visit,full),"Erdos142Interval90.PackedLeft.by_family");
const rank=candidate.slice(full,candidate.indexOf("set_option maxRecDepth",candidate.indexOf("def checkRank",full)))+
 "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 0 in\ntheorem checked14 : checkRank 14 = true := by decide +kernel\nend Erdos142Interval90.PackedLeft.Full";
module("H2PlaneRank14",["H2PlaneVisit","H2Data"],rank,"Erdos142Interval90.PackedLeft.Full.checked14");
write("H2PlaneStandalone",candidate);
console.log(JSON.stringify({bytes:Buffer.byteLength(candidate),sha256:hash(candidate)}));
