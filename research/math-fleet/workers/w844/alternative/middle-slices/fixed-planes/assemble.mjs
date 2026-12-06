/** Generate each certified residue-class mask and reconstruct its original registered interval. */
import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {Buffer} from "node:buffer";
const here=new URL(".",import.meta.url);
const read=f=>readFileSync(new URL(f,here),"utf8");
const make=function(leanHeader,joined,upper=131072){const levels=[[14,4,2],[62,6,4],[254,8,5],[1022,10,7],[4094,12,9],[16382,14,11],[16384,16,10],[32768,16,11],[65534,16,12],[65536,17,12],[131072,18,13]].filter(([limit])=>limit<=upper);const literal=(g,d)=>{let mask=1n;for(let j=0;j<d;j++)mask|=mask<<(BigInt(g)<<BigInt(j));return "0x"+mask.toString(16);};let defs=levels.map(([l,g,d])=>`private def mask${l} : ℕ := ${literal(g,d)}\n\nprivate theorem mask${l}_eq : mask${l} = H2Seg.periodic ${g} ${d} := by decide +kernel`).join("\n\n");let test=levels.map(([l,g,d])=>`  if n ≤ ${l} then planeSum z mask${l} ${g} % ${2**g-1} else`).join("\n");let proof=levels.map(([l,g,d])=>`  · exact plane_rank z n ${l} ${g} ${d} ${2**g-1} mask${l} hz h${l} (by decide) mask${l}_eq (by decide)`).join("\n");let helper=leanHeader+"\n"+defs+"\n\n"+`private noncomputable def planePop (z n : ℕ) : ℕ :=\n${test}\n  H1P2E.ecnt z n\n\nprivate theorem planePop_eq {z n : ℕ} (hz : z < 2^n) : planePop z n = H1P2E.ecnt z n := by\n  unfold planePop\n  split_ifs with ${levels.map(r=>"h"+r[0]).join(" ")}\n${proof}\n  · rfl\n\nprivate noncomputable def planeChunk (mask width : ℕ) : ℕ :=\n  Bool.rec (planePop (mask % 2^width) width) 0 (Nat.beq width 0)\n\nprivate theorem planeChunk_eq : planeChunk = chunkExact := by\n  funext mask width\n  unfold planeChunk chunkExact\n  exact congrArg (fun v : ℕ => Bool.rec (motive := fun _ => Nat) v 0 (Nat.beq width 0))\n    (planePop_eq (Nat.mod_lt mask (Nat.two_pow_pos width)))\n\n`;const old="W844.JoinedSlices.joined chunkExact 524286 mask S";if(joined.split(old).length!==2)throw Error("Expected unique signed population-count call");const target=joined.replaceAll("W844MiddlePartitions4.Joined","W844MiddlePartitions4.FixedPlanes").replace("/-- Combine the two",helper+"/-- Combine the two").replace(old,old.replace("chunkExact","planeChunk")).replace("  unfold piece pieceSlices\n","  unfold piece pieceSlices\n  rw [planeChunk_eq]\n");return target};
const transplant=function transplanted(source,old,modern,window){const from="W844MiddlePartitions4",local="W844MiddleSlice4_"+window;const strip=(s,n)=>s.slice(s.indexOf("namespace "+from+"."+n),s.indexOf("\nend "+from+"."+n)+("\nend "+from+"."+n).length).replaceAll(from,local);const donor=strip(old,"Joined"),fresh=strip(modern,"FixedPlanes");if(source.split(donor).length!==2)throw new Error("Expected one byte-identical original joined evaluator");const proposal=source.replace(donor,fresh).replaceAll("rw [← "+local+".Joined.run_eq","rw [← "+local+".FixedPlanes.run_eq");if(proposal.split("rw [← "+local+".FixedPlanes.run_eq").length!==(window===1?31:32)||proposal.includes("#print axioms")||!proposal.includes("theorem OMA.solution"))throw new Error("Expected 31 numerical deltas and one canonical solution");return proposal;};
const pinnedInputs = {1: "7728a647e2eb98b6250003a190a14ea8eee96694", 2: "576d63e58d671b8637466fb4cd2d071cbba5bd53"};
function readJoinedSource(part, name) {
  const gitPath = "research/math-fleet/workers/w844/alternative/middle-slices/stock/" + name;
  return execFileSync("git", ["show", pinnedInputs[part] + ":" + gitPath], { cwd: here, encoding: "utf8", maxBuffer: 1048576 });
}
const original=read("../prepared/Joined4.lean"), header=read("base.lean.inc");
for(const [part,maximum] of [[1,65536],[2,131072]]){
  const fresh=make(header,original,maximum),name="OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1"+".H"+part+".lean";
  if(part===2 && fresh!==read("FixedPlanes4.lean"))throw Error("The derived module differs");
  const result=transplant(readJoinedSource(part,name),original,fresh,part);
  if(result!==read("proofs/"+name))throw Error("The proposed registered proof differs: "+name);
  console.log(JSON.stringify({name,utf8:Buffer.byteLength(result,"utf8"),signedCheckpoints:part===1?30:31}));
}
