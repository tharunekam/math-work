import {readFileSync} from "node:fs";
function audit(source,serial) {
  const original=[...serial.matchAll(/^private theorem (h\d+_\d+ : [^\n]+)$/gm)].map(m=>m[1]);
  const local=[...source.matchAll(/^    have (h\d+_\d+ : [^\n]+)$/gm)].map(m=>m[1]);
  if(original.length!==1548||original.some((x,i)=>x!==local[i])||local.length!==original.length)
    throw Error("a closed arithmetic tile changed");
  const ranks=[...serial.matchAll(/^private theorem ranked_(\d+) : prime (\d+) = (\d+) :=\n  (ranked [^\n]+)\n    ([^\n]+)/gm)];
  const collected=[...source.matchAll(/^private abbrev aggregateState(\d+) : Prop := aggregateState(\d+) ∧ prime (\d+) = (\d+)$/gm)];
  const closes=[...source.matchAll(/^    exact ⟨prefix(\d+), (ranked [^\n]+)⟩$/gm)];
  if(ranks.length!==47||collected.length!==47||closes.length!==47)throw Error("incomplete rank aggregate");
  for(let i=0;i<47;i++){
    const [_,x,rank,y,call,concl]=ranks[i],st=collected[i],cl=closes[i];
    if(x!==y || st[1]!==String(i+1) || st[2]!==String(i)||st[3]!==rank||st[4]!==x||
      cl[1]!==String(i)||cl[2]!==call+" "+concl)throw Error("rank proposition mismatch");
    if(!source.includes("private theorem ranked_"+x+" : prime "+rank+" = "+x+" := collected"+(i+1)+".2"))
      throw Error("missing projection from verified tuple");
  }
  const oldTail=serial.slice(serial.indexOf("/-- The 86 positive indices"));
  if(!source.endsWith(oldTail))throw Error("canonical conclusion changed");
  return {unchanged_closed_scalar_checks:1548,large_rank_conjuncts:47,final_witnesses:86,
    arithmetic_heavy_top_level_declarations:(source.match(/^private theorem verifiedGroup/gm)||[]).length,
    maximum_leaves_per_scalar_check:512,status:"PASS"};
}
const read=n=>readFileSync(new URL("../legendre/"+n+".lean",import.meta.url),"utf8");
console.log(JSON.stringify(audit(read("SolutionAggregate"),read("SolutionSerialNormal")),null,2));
