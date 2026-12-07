/** Rebuild the single-file alternative and its separately kernel-checkable generic theorem. */
import {createHash} from "node:crypto";
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";
const [original,lab,out]=process.argv.slice(2);
const read=p=>readFileSync(p,"utf8");
const trim=src=>src.replace(/^import [^\n]*\n/gm,"").replace(/^#print axioms [^\n]*\n/gm,"").trim();
const hash=s=>createHash("sha256").update(s).digest("hex");
const src=read(original);
if(hash(src)!=="b4911216d3951a6f0a177940a96a12321ab7623421b45549b8ee3f507b7b5de6")throw Error("Original incremental source mismatch");
const previous=trim(read(join(lab,"IncrementalTwelve.lean")));
const policy=trim(read(join(lab,"SelectedTwelve.lean")));
const increment=trim(read(join(lab,"IncrementalSelected.lean")));
if(src.split(previous).length!==2)throw Error("Original incremental body mismatch");
const candidate=src.replace(previous,policy+"\n\n"+increment).replaceAll("IncrementalTwelve.good","IncrementalSelected.good");
if(hash(candidate)!=="d8c55c694443cae3cd1a3dba6f640275ef4f4fdb5a8185d7d191b55d27ed23b5")throw Error("Selected-layout source hash mismatch");
mkdirSync(out,{recursive:true});
const write=(name,content)=>writeFileSync(join(out,name+".lean"),content);
function module(dep,body,end){return "import "+dep+"\n\nnamespace OMA.Erdos142P22\n\n"+body+"\n\n#print axioms "+end+"\nend OMA.Erdos142P22\n";}
write("H2Selected",module("H2Right",policy,"Erdos142Interval90.SelectedTwelve.packed"));
write("H2SelectedPropagation",module("H2Selected",increment,"Erdos142Interval90.IncrementalSelected.good_sound"));
const pilot=trim(read(join(lab,"IncrementalTwelvePilot.lean"))).replaceAll("IncrementalTwelve","IncrementalSelected");
write("H2SelectedPilot",module("H2SelectedPropagation",pilot,"Erdos142Interval90.IncrementalSelected.pilot"));
write("H2SelectedStandalone",candidate);
console.log(JSON.stringify({bytes:Buffer.byteLength(candidate),sha256:hash(candidate)}));
