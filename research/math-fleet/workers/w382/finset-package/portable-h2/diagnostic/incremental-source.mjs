/** Generate the alternate standalone candidate, its ordinary-kernel modules and same-word pilot. */
import {createHash} from "node:crypto";
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";
const [canonical,lab,out]=process.argv.slice(2);
const read=p=>readFileSync(p,"utf8");
const src=read(canonical);
if(createHash("sha256").update(src).digest("hex")!=="d408084335f536e9cb8265f845af4f358e47ca9772fd7b2801791955f367b0ad")throw Error("Wrong original source");
function swap(s,from,to){if(s.split(from).length!==2)throw Error("Unexpected marker "+from);return s.replace(from,to);}
function mainBody(s){return s.replace(/^import [^\n]+\n/gm,"").replace(/^#print axioms [^\n]*\n/gm,"").trim();}
const increment=mainBody(read(join(lab,"IncrementalTwelve.lean")));
const pilot=mainBody(read(join(lab,"IncrementalTwelvePilot.lean")));
mkdirSync(out,{recursive:true});
const write=(file,body)=>writeFileSync(join(out,file),body);
const module=(imports,body,decl)=>imports.map(x=>"import "+x).join("\n")+"\n\nnamespace OMA.Erdos142P22\n\n"+body+"\n\n#print axioms "+decl+"\nend OMA.Erdos142P22\n";
write("H2Increment.lean",module(["H2Right"],increment,"Erdos142Interval90.IncrementalTwelve.good_sound"));
write("H2IncrementPilot.lean",module(["H2Increment"],pilot,"Erdos142Interval90.IncrementalTwelve.pilot"));
const visitStart=src.lastIndexOf("namespace Erdos142Interval90.PackedLeft\n",src.indexOf("abbrev caps"));
const full=src.indexOf("namespace Erdos142Interval90.PackedLeft.Full");
const marker="    apply ImplicitTwelve.from_list (words := [front ||| (p.word id <<< 22)]) _ (by simp) free (joined_known held tail)\n    simpa only [List.all_cons,List.all_nil,Bool.and_true] using yes";
function switchVisit(v){
 return swap(v,marker,"    exact IncrementalTwelve.good_sound free (joined_known held tail) yes")
    .replaceAll("ImplicitTwelve.good","IncrementalTwelve.good");
}
const visit=switchVisit(src.slice(visitStart,full));
write("H2IncrementVisit.lean",module(["H2Filters","H2Increment"],visit,"Erdos142Interval90.PackedLeft.by_family"));
const idStart=src.indexOf("def checkRank",full),checks=src.indexOf("set_option maxRecDepth",idStart);
const rank14=src.slice(full,checks).replace("ImplicitTwelve.good","IncrementalTwelve.good")+
 "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 0 in\ntheorem checked14 : checkRank 14 = true := by decide +kernel\nend Erdos142Interval90.PackedLeft.Full";
write("H2IncrementRank14.lean",module(["H2IncrementVisit","H2Data"],rank14,"Erdos142Interval90.PackedLeft.Full.checked14"));
let alt=src.slice(0,visitStart)+visit+src.slice(full).replaceAll("ImplicitTwelve.good","IncrementalTwelve.good");
alt=swap(alt,"end Erdos142Interval90.ImplicitTwelve\n\nnamespace Erdos142Interval90.TruthColumns","end Erdos142Interval90.ImplicitTwelve\n\n"+increment+"\n\nnamespace Erdos142Interval90.TruthColumns");
write("H2IncrementStandalone.lean",alt);
console.log(JSON.stringify({bytes:Buffer.byteLength(alt),sha256:createHash("sha256").update(alt).digest("hex")}));
