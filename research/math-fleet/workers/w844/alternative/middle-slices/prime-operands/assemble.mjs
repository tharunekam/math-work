import { readFileSync } from "node:fs";
const here = new URL(".", import.meta.url);
const read = path => readFileSync(new URL(path, here), "utf8");
const cutHelper = read("operand-cut.lean.inc");
const fold=function(source,namespace){const tag="namespace "+namespace+".FixedPlanes",idx=source.indexOf(tag),end=source.indexOf("\nend "+namespace+".FixedPlanes",idx);if(idx<0||end<0)throw Error("No fixed plane module");const old=source.slice(idx,end),k=old.indexOf("/-- Combine the two"),ap=old.indexOf("theorem piece_eq"),body=old.slice(k,ap);if((body.match(/cutCountE/g)??[]).length!==2)throw Error("Expected exactly two projected full weights");const repaired=old.slice(0,k)+cutHelper+body.replaceAll("cutCountE","fastCut")+old.slice(ap).replace("  unfold piece pieceSlices\n","  unfold piece pieceSlices\n  simp only [fastCut_eq]\n");return source.slice(0,idx)+repaired+source.slice(end)};
function injectPrime(source,i,prime){const namespace="W844MiddleSlice4_"+i;const at="\nnamespace W844Interval4_"+i+"\n";if(source.split(at).length!==2)throw Error("Unrecognized interval");const privateModule=prime.replace(/^import FixedPlanes4\n/,"").replaceAll("W844MiddlePartitions4",namespace).replace(/\n#print axioms[^\n]+/g,"").trim();const target=source.replace(at,"\n"+privateModule+"\n"+at).replaceAll("rw [← "+namespace+".FixedPlanes.run_eq","rw [← "+namespace+".PrimeOperands.run_eq");const count=(target.match(/rw \[← W844MiddleSlice4_\d\.PrimeOperands.run_eq/g)??[]).length;if(count!==(i===1?30:31))throw Error("Missing original checkpoint");return target;}
const prefix="OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H";
for (const i of [1,2]) {
  const name=prefix+i+".lean";
  const source=read("../fixed-planes/proofs/"+name);
  const candidate=injectPrime(fold(source,"W844MiddleSlice4_"+i),i,read("PrimeOperands4.lean"));
  if (candidate!==read("proofs/"+name)) throw Error("Immutable source mismatch at "+name);
  console.log(name,Buffer.byteLength(candidate,"utf8"));
}
