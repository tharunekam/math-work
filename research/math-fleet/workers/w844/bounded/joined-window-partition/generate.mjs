import fs from "node:fs";
import path from "node:path";

function costSplit(parent,source,intervals) {
  const origin="OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1";
  const root=origin+".H1.R1";const mod=id=>"R_"+id.replaceAll(".","_");
  const span=[[0,15],[15,16],[16,18],[18,30]];
  const groups=span.map(([a,b])=>intervals.slice(a,b));
  const totals=groups.map(rows=>rows.reduce((n,r)=>n+BigInt(r.delta),0n));
  const ends=[0,...groups.map(rows=>Number(rows.at(-1).end))];
  const defPart=parent.match(/def H1 : Prop :=\n([\s\S]*?)\n  part 4718592 = /)[1];
  const equation=(lo,hi,d,part="part ")=>part+hi+" = "+(lo?part+lo+" + ":"")+"("+d+" : ℤ)";
  const eq=groups.map((rows,i)=>equation(ends[i],ends[i+1],totals[i]));
  const final=equation(0,4718592,totals.reduce((a,b)=>a+b,0n));
  const desc=[
    "Contribution of the first fifteen signed checkpoint equations.",
    "Contribution of the last 32,768-position checkpoint.",
    "Contribution of the two first four-block checkpoints of length 65,536.",
    "Contribution of the final twelve signed checkpoint equations."];
  const red=["import OMAReductions."+mod(origin),"",
    "/-! Khai-Hoan Nguyen-Dang found the counterexample. The segmented sieve is due to @tushargupta-hy, and the endpoint reduction to @VestigeClub. @tharunekam computed the consecutive signed intervals below. -/","",
    "open Finset ArithmeticFunction","","namespace OMA."+mod(root),"",
    ...groups.flatMap((r,i)=>["/-- "+desc[i]+" -/","def H"+(i+1)+" : Prop :=",defPart,"  "+eq[i],""]),
    "theorem main : H1 → H2 → H3 → H4 → OMA."+mod(origin)+".H1 := by","  intro h1 h2 h3 h4",
    defPart,...eq.map((e,i)=>"  change "+e+" at h"+(i+1)),"  change "+final,"  omega","","end OMA."+mod(root),""].join("\n");
  const local="W844MiddleSlice4_1",scope="W844Interval4_1";
  const base=source.slice(0,source.indexOf("namespace "+scope+"\n")).replace("import OMAReductions."+mod(origin)+"\n","import OMAReductions."+mod(root)+"\n");
  const at=source.indexOf("  have hp (a : ℕ)");
  const endHp=source.indexOf("  change "+local+".PublicPrefix.part",at);
  if(at<0 || endHp<0 || !source.slice(at,endHp).includes("part_eq_state"))throw Error("Public prefix transport changed");
  const hp=source.slice(at,endHp).trimEnd();
  const children=groups.map((g,i)=>{
    const lo=ends[i],hi=ends[i+1];
    let total=0n,last="initialState",cursor=lo;
    const lines=["namespace "+scope,"",`abbrev At (a : ℕ) (v : ℤ) : Prop := ${local}.H2MiddleChain.state 30110134441897 31110 2343 175 a = ${local}.H2MiddleChain.state 30110134441897 31110 2343 175 ${lo} + v`,"",`theorem initialState : At ${lo} 0 := by simp [At]`,""];
    for(const row of g) {
      if(Number(row.start)!==cursor || Number(row.end)!==cursor+Number(row.width)*Number(row.blocks)) throw Error("Gap in certified intervals");
      const start=source.indexOf("private theorem delta"+row.end+" :");
      const finish=source.indexOf("\ntheorem m"+row.end+" :",start);
      if(start<0||finish<0)throw Error("Missing original checkpoint");
      const original=source.slice(start,finish).trimEnd();
      const pattern=new RegExp("^private theorem delta"+row.end+" : ([^\\n]+) := by\\n([\\s\\S]+)$");
      const [,statement,body]=original.match(pattern)||[];
      if(!body||!statement.includes(`runL ${row.width} ${row.blocks} ${row.start} = (${row.delta} : ℤ)`)||!body.includes("decide +kernel"))throw Error("Checkpoint source differs");
      total+=BigInt(row.delta);
      lines.push(`private noncomputable def verified${row.end} : PLift (${statement}) := ⟨by`,body,"⟩","",
        `theorem m${row.end} : At ${row.end} (${total}) :=`,
        `  ${local}.W844Large4.midAdvance (A := ${row.start}) ${row.width} ${row.blocks} (${row.delta}) ${last}`,
        `    (he := verified${row.end}.down) (hadd := by omega)`,"");
      cursor=Number(row.end);last="m"+row.end;
    }
    if(cursor!==hi||total!==totals[i])throw Error("Cumulative mismatch");
    lines.push("end "+scope,"","theorem OMA.solution : OMA."+mod(root)+".H"+(i+1)+" := by",hp,
        "  change "+equation(lo,hi,total,local+".PublicPrefix.part 30110134441897 31110 2343 "),
        lo?`  rw [hp ${hi}, hp ${lo}]`:`  rw [hp ${hi}]`,lo?`  exact ${scope}.${last}`:`  simpa only [${scope}.At, ${local}.H2MiddleChain.start, zero_add] using ${scope}.${last}`,"end","");
    return base+lines.join("\n");
  });
  return {root,red,children,groups:groups.map((g,i)=>({from:ends[i],to:ends[i+1],delta:totals[i].toString(),rows:g.length,blocks:g.reduce((s,r)=>s+Number(r.blocks),0)}))};
}

const [parent,original,manifest,output]=process.argv.slice(2);
if (!output) throw Error("Usage: node generate.mjs <parent.lean> <original-window.lean> <modules.json> <output>");
const r=costSplit(fs.readFileSync(parent,"utf8"),fs.readFileSync(original,"utf8"),JSON.parse(fs.readFileSync(manifest,"utf8")).windows[0].numericalIntervals);
for (const folder of ["proofs","reductions"]) fs.mkdirSync(path.join(output,folder),{recursive:true});
fs.writeFileSync(path.join(output,"reductions",r.root+".lean"),r.red);
for(let i=0;i<r.children.length;i++) fs.writeFileSync(path.join(output,"proofs",r.root+".H"+(i+1)+".lean"),r.children[i]);
