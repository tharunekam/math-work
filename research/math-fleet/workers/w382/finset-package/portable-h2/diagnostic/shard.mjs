/** Split the canonical source into independently kernel-checkable diagnostic modules. */
import {createHash} from "node:crypto";
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";

function shard(source) {
  const start=marker=>{const i=source.indexOf(marker);if(i<0)throw Error("Missing Lean marker "+marker);return i;};
  function around(marker,ns){const at=start(marker),i=source.lastIndexOf("namespace "+ns+"\n",at);if(i<0)throw Error(ns);return i;}
  const basics=start("namespace FourTermInterval\n\n/-- No nonconstant");
  const geometry=start("namespace FourTermInterval.Extrema");
  const right=start("namespace FourTermInterval.AvailabilityCatalogue");
  const truth=start("namespace Erdos142Interval90.TruthColumns");
  const data=around("private def pages","Erdos142Interval90.TailDictionary");
  const filters=around("def hasFront","Erdos142Interval90.PackedLeft");
  const visit=around("abbrev caps","Erdos142Interval90.PackedLeft");
  const full=start("namespace Erdos142Interval90.PackedLeft.Full");
  const physicalEnd=source.indexOf("set_option maxRecDepth",start("def entry (k : Nat) : Entry"));
  const fullEnd=source.indexOf("set_option maxRecDepth",start("def checkRank"));
  if(!(basics<geometry&&geometry<right&&right<truth&&truth<data&&data<physicalEnd&&physicalEnd<filters&&filters<visit&&visit<full&&full<fullEnd))throw Error("Module order");
  const out={};
  function module(name,imports,body) {
    out[name]=imports.map(i=>"import "+i).join("\n")+"\n\nnamespace OMA.Erdos142P22\n\n"+body.trim()+"\n\nend OMA.Erdos142P22\n";
  }
  module("H2Basics",["Std"],source.slice(basics,geometry));
  module("H2Physics",["H2Basics"],source.slice(geometry,right));
  module("H2Right",["H2Physics"],source.slice(right,truth)+"\n#print axioms Erdos142Interval90.ImplicitTwelve.from_list\n");
  module("H2Ranks",["H2Physics"],source.slice(truth,data));
  const contains=`theorem contains_of_checked {s : Nat → Bool} (free : Free s 23) {k : Nat} (size : count s 0 23 = k)
    (physical : (entry k).truth = validMasks 23 k) : Occurs (entry k).members (mask s 0 23) := by
  apply (entry k).covers
  rw [physical]
  exact valid_member free size
end Erdos142Interval90.TailDictionary`;
  module("H2Data",["H2Ranks"],source.slice(data,physicalEnd)+contains);
  module("H2Filters",["H2Ranks"],source.slice(filters,visit));
  module("H2Visit",["H2Filters","H2Right"],source.slice(visit,full)+"\n#print axioms Erdos142Interval90.PackedLeft.by_family\n");
  const generic=source.slice(start("theorem exact_twenty_two {s"),source.indexOf("end Erdos142Interval90.PackedLeft.Full",full)).replace("theorem exact_twenty_two {s",`theorem exact_twenty_two_of_checks
    (domain : ∀ k, 9 ≤ k → k ≤ 14 → (entry k).truth = TruthColumns.validMasks 23 k)
    (checked : ∀ k, 9 ≤ k → k ≤ 14 → checkRank k = true) {s`).replace("TailDictionary.contains legal eq lo hi","TailDictionary.contains_of_checked legal eq (domain k lo hi)");
  module("H2Transfer",["H2Visit","H2Data"],source.slice(full,fullEnd)+generic+"#print axioms exact_twenty_two_of_checks\nend Erdos142Interval90.PackedLeft.Full");
  const range=[9,10,11,12,13,14];
  for(const k of range) {
    const flags="set_option maxRecDepth 65536 in\nset_option maxHeartbeats 0 in\n";
    const opens="namespace Erdos142Interval90.PackedLeft.Full\nopen Erdos142Interval90.TailDictionary Erdos142Interval90.TruthColumns\n\n";
    const singles=[
      ["H2Domain","H2Data",`domain${k}`,`(entry ${k}).truth = validMasks 23 ${k}`],
      ["H2Traversal","H2Transfer",`traversal${k}`,`runFamily (entry ${k}).members ${k} (fun _ => true) = true`],
      ["H2Continue","H2Transfer",`checked${k}`,`checkRank ${k} = true`],
    ];
    for(const [prefix,dep,name,type] of singles)module(prefix+k,[dep],opens+flags+"theorem "+name+" : "+type+" := by decide +kernel\n\n#print axioms "+name+"\nend Erdos142Interval90.PackedLeft.Full");
  }
  const cases=(name)=>"    have choices : k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 := by omega\n    rcases choices with h|h|h|h|h|h <;> subst k\n"+range.map(k=>"    · exact "+name+k).join("\n");
  module("H2Join",range.flatMap(k=>["H2Domain"+k,"H2Continue"+k]),`namespace Erdos142Interval90.PackedLeft.Full
open FourTermInterval
theorem exact_twenty_two {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 22) : count s 0 90 ≤ 40 := by
  apply exact_twenty_two_of_checks _ _ free left
  · intro k lo hi
${cases("domain")}
  · intro k lo hi
${cases("checked")}
#print axioms exact_twenty_two
end Erdos142Interval90.PackedLeft.Full`);
  return out;
}

const [sourcePath,output]=process.argv.slice(2);
const raw=readFileSync(sourcePath);
if(createHash("sha256").update(raw).digest("hex")!=="d408084335f536e9cb8265f845af4f358e47ca9772fd7b2801791955f367b0ad")throw Error("Canonical source hash mismatch");
mkdirSync(output,{recursive:true});
for(const [name,body] of Object.entries(shard(raw.toString("utf8"))))writeFileSync(join(output,name+".lean"),body);
