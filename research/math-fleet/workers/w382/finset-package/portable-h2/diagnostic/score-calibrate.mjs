/** Isolate the computational declarations so algebra diagnostics and both giant numerals receive independent receipts. */
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";
const [canonical,out]=process.argv.slice(2),s=readFileSync(canonical,"utf8");
if(createHash("sha256").update(s).digest("hex")!=="0ab7afdb57a28d43312e7a1965b4ade1b8b449d5ccef6b5a8f28b938fe350e07")throw Error("Wrong canonical source");
mkdirSync(out,{recursive:true});
function span(from,to,offset=0){const i=s.indexOf(from,offset),j=s.indexOf(to,i+from.length);if(i<0||j<i)throw Error(from+" -> "+to);return s.slice(i,j).trim();}
function ns(name,body,opens=""){return "namespace "+name+"\n"+opens+"\n\n"+body+"\n\nend "+name;}
function file(name,imports,body){writeFileSync(join(out,name+".lean"),imports.map(x=>"import "+x).join("\n")+"\n\nnamespace OMA.Erdos142P22\n\n"+body+"\n\nend OMA.Erdos142P22\n");}
const root="Erdos142Interval90.",key=n=>"namespace "+root+n;
const theoryStart=s.indexOf(key("WindowPlanes")),localStart=s.indexOf(key("WindowPlanes"),theoryStart+1),dataStart=s.indexOf(key("ScoreRows")),lookupStart=s.indexOf(key("ScoreLookup")),packStart=s.indexOf(key("PlanePacking"));
if(!(theoryStart<localStart&&localStart<dataStart&&dataStart<lookupStart&&lookupStart<packStart))throw Error("Source ordering");
const prefix=key("TruthColumns"),first=s.indexOf(prefix),endTruth=s.indexOf("end "+root+"TruthColumns",first);
file("H2PlaneTruth",["Std"],s.slice(first,endTruth)+"end "+root+"TruthColumns");
file("H2PlaneAlgebra",["H2PlaneTruth"],s.slice(theoryStart,localStart).trim()+"\n#print axioms "+root+"WindowPlanes.assemble_get\n#print axioms "+root+"WindowPlanes.leBits_at");
const direct=ns(root+"DirectTwelve",span("private def page (i : Nat)","private def reason (word : Nat)"));
file("H2PlaneCaps",["Std"],direct);
file("H2LocalProof",["H2PlaneAlgebra","H2PlaneCaps"],s.slice(localStart,dataStart).trim()+"\n#print axioms "+root+"WindowPlanes.local_value");
file("H2OnlyRows",["Std"],s.slice(dataStart,lookupStart).trim());
file("H2LookupProof",["H2LocalProof","H2OnlyRows"],s.slice(lookupStart,packStart).trim()+"\n#print axioms "+root+"ScoreLookup.result_value");

const tr=ns(root+"TruthColumns",[span("def append (lo hi k : Nat)","theorem append_get"),
 span("def increment (c : Nat)","def value (i : Nat)")].join("\n\n"));
const win=ns(root+"WindowPlanes",[span("def plus : List Nat", "theorem plus_value",theoryStart),
 span("def higher (previous x y : Nat)", "private theorem step_value",theoryStart),
 span("def assemble (stride : Nat)", "theorem assemble_get",theoryStart),
 span("def replicate (stride bits : Nat)", "theorem replicate_eq",theoryStart),
 span("def localPlane (width start len bit : Nat)", "theorem localPlane_at",localStart),
 span("def four (f : Nat → Nat)", "private theorem recover4",localStart)].join("\n\n"),"open "+root+"TruthColumns");
const lookup=ns(root+"ScoreLookup",[span("def get (a : Array Nat)", "theorem get_map",lookupStart),
 span("def digit (row bits which : Nat)", "private theorem lowPlane_at",lookupStart),
 span("private def midPlane (bit : Nat)","private theorem midPlane_at",lookupStart),
 span("def outputPlane (width family bit : Nat)","theorem outputPlane_at",lookupStart)].join("\n\n"),"open "+root+"WindowPlanes "+root+"TruthColumns");
const pack=ns(root+"PlanePacking",[span("def domain (width : Nat)","theorem constant_value",packStart),
 span("def costs (width start : Nat)","theorem costs_value",packStart),
 span("def choices (width : Nat)","theorem choice_sound",packStart)].join("\n\n"),"open "+root+"TruthColumns "+root+"WindowPlanes "+root+"ScoreLookup");
const layouts=ns(root+"ImplicitTwelve",span("def near : List (List Nat)", "def packs (board"));
file("H2PlaneNumbers",["H2PlaneCaps","H2OnlyRows"],[tr,win,lookup,pack,layouts].join("\n\n"));
for(const [name,w,f,u] of [["Near",22,0,13],["Far",23,1,14]]){
 const label=name.toLowerCase();
 const row=ns(root+"PlanePacking","set_option maxRecDepth 65536 in\nset_option maxHeartbeats 0 in\ntheorem "+label+"_covered : cover "+w+" "+f+" "+u+" "+label+" = domain "+w+" := by decide +kernel\n#print axioms "+label+"_covered","open "+root+"ImplicitTwelve");
 file("H2Numeric"+name,["H2PlaneNumbers"],row);
}
