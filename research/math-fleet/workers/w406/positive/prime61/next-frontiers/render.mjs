import {readFileSync, writeFileSync, mkdirSync} from "node:fs";
import {dirname, join, resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
import {compactPrices} from "./compact-prices.mjs";

const folder = dirname(fileURLToPath(import.meta.url));
const worker = dirname(dirname(folder));
const parent = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1";
const prime61 = parent + ".H1.R1.H1.R1";
const expected = new Map([
  [1, "6566716161425630603e5ebdc503c64c0fae24d2"],
  [3, "512b1e587343b3b3c0e9f514e57f17aa3b7cd7df"],
]);
const text = path => readFileSync(path, "utf8");
function gitBlob(source) {
  const bytes = Buffer.from(source, "utf8");
  return createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex");
}

export function renderFrontier(section, base, rootRule, headerCommon, factorRecords) {
 const OMA=n=>"OMA.R_"+n.replaceAll(".","_"), id=base+".H"+section.arm+".R1",root=section.root;
 const parentModule=OMA(base),name=OMA(id), registeredParent=parentModule+".H"+section.arm;
 const set=x=>"{"+x.join(",")+"}", state=s=>[s.level,s.b,s.c,s.D,set(s.X)].join(" ");
 const tuple=s=>"("+[s.b,s.c,s.D,set(s.X)].join(",")+")";const key=s=>[s.level,s.b,s.c,s.D,s.X.join(",")].join("/");
 const tpl=rootRule.slice(rootRule.indexOf("def H1 : Prop :="),rootRule.indexOf("/--",rootRule.indexOf("def H1 : Prop :="))).trimEnd();
 const cuts=section.retained_hypotheses,lookup=new Map(cuts.map((t,i)=>[key(t.state),"h"+(i+1)]));
 const divisors=new Map(factorRecords.filter(r=>r.arm===section.arm).map(r=>[r.preorder,r.factors]));
 const entries=[`import OMAReductions.${parentModule.replace("OMA.","")}`, "import Mathlib.Data.Finset.Card","import Mathlib.Data.Finset.Prod","import Mathlib.Data.Fintype.Fin","",
 `/-! Four original frontier states suffice for the prime-${root.b} child. TheBarLab`,
 `provided the registered recurrence, W43 and W36 developed the search, and W114`,
 `encoded the exact price rows. The ${section.closed_local_states} local states below use explicit proper factors`,
 `to certify every disallowed composite. The retained states preserve fuel,`,
 `multiplicity of three, scale and the full set of prime factors. -/`,"",
 "open Finset","namespace "+name,""];
 for(let[i,c]of cuts.entries()){entries.push("/-- The exact level-"+c.state.level+" witness at "+c.state.b+". -/",tpl.replace("def H1","def H"+(i+1)).replace("W 45 47 1 268435456 {13,19,31,43,47}","W "+state(c.state)),"")}
 entries.push("section","","set_option maxRecDepth 131072 in","set_option maxHeartbeats 100000000 in",`theorem main : H1 → H2 → H3 → H4 → ${registeredParent} := by`,headerCommon.trimEnd(),"    change "+cuts.map(x=>"has "+state(x.state)).concat("has "+state(root)).join(" →\n      "),"    intro h1 h2 h3 h4");
 for(let row of [...section.rows].reverse()){const s=row.state,w=row.witness,node="n"+row.preorder,args=state(s);
   if(lookup.has(key(s)))throw Error("unexpected repeated or retained state");entries.push("    have "+node+" : has "+args+" := by");
   if(w.terminal){entries.push("      apply extend","      exact Or.inl (by decide +kernel)");lookup.set(key(s),node);continue}
   const cs=w.children,ds=divisors.get(row.preorder);if(!ds)throw Error("missing local proper factors");
   const costs=w.costs.map(String),freq=new Map();for(let x of costs)freq.set(x,(freq.get(x)??0)+1);
   const usual=[...freq].sort((a,b)=>b[1]-a[1])[0][0];const cond=s.X.flatMap((f,i)=>costs[i]===usual?[]:["if f="+f+" then "+costs[i]+" else "]).join("");
   const price=cond?"(fun f => (("+cond+usual+") : ℚ)/"+w.scale+")":"(fun _ => ("+usual+"/"+w.scale+" : ℚ))";
   const setChildren=cs.length?"{"+cs.map(tuple).join(",")+"}":"∅";
   entries.push(`      refine checked ${s.level-1} ${s.b} ${s.c} ${s.D} ${set(s.X)} ${w.z} ${w.H} ${w.e}`,
      "        "+price+" ("+w.rate+"/"+w.scale+" : ℚ)",
      "        ["+ds.join(",")+"] "+setChildren+" (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_");
   const finite=["      · refine fromFinite _ _ (fun k j U => ?_) ?_","        · infer_instance","        · decide +kernel"];
   entries.push(...finite,...finite);
   if(!cs.length&&BigInt(w.z)===BigInt(s.b)+1n){entries.push("      · intro k j U hU","        dsimp only [v]","        intro hk hlo hhi hx","        omega")}else entries.push(...finite);
   if(!cs.length)entries.push("      · intro t member","        exact False.elim ((Finset.notMem_empty _) member)");
   else{entries.push("      · intro t member","        simp only [Finset.mem_insert,Finset.mem_singleton] at member","        rcases member with "+cs.map(x=>"rfl").join(" | "));for(const ch of cs){const proof=lookup.get(key(ch));if(!proof)throw Error("child not available "+key(ch));entries.push("        "+(cs.length>1?"· ":"")+"exact "+proof)}}
   lookup.set(key(s),node)
 }
 entries.push("    exact "+lookup.get(key(root)),"","end","","end "+name,"");return {id,source:entries.join("\n")};
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const registered = text(join(worker, "fallback", "reductions", parent + ".lean"));
  if (gitBlob(registered) !== "a85f570615805b4f734d39b1c2969d3d8f81d114")
    throw new Error("The signed finite-43 parent differs from sequence 50488");
  const start = registered.indexOf("    have fromFinite");
  const end = registered.indexOf("    change (∃ W : Family", start);
  if (start < 0 || end < 0) throw new Error("Missing the original finite-domain or local-rule preamble");
  const originalRule = registered.slice(start, end).replace("letI : Decidable", "haveI : Decidable");
  const algebra = originalRule + text(join(folder, "witness-glue.lean.inc"));
  const sections = JSON.parse(text(join(folder, "closed-local-rows.json"))).branches;
  const factors = JSON.parse(text(join(folder, "proper-factor-certificates.json"))).rows;
  const output = process.argv[2] || join(folder, "reductions");
  mkdirSync(output, {recursive: true});
  for (const section of sections) {
    const rows = section.rows.map(row => ({...row, witness: compactPrices(row.state, row.witness)}));
    const document = renderFrontier({...section, rows}, prime61, registered, algebra, factors);
    const digest = gitBlob(document.source);
    if (digest !== expected.get(section.arm)) throw new Error("Reconstructed source differs for arm " + section.arm);
    writeFileSync(join(output, document.id + ".lean"), document.source, "utf8");
    console.log(JSON.stringify({arm: section.arm, target: document.id, bytes: Buffer.byteLength(document.source), git_blob: digest}));
  }
}
