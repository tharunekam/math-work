import { readFileSync } from "node:fs";
const here = new URL(".", import.meta.url);
const read = path => readFileSync(new URL(path, here), "utf8");
function splitWindow(parent, source, all, interval) {
  const origin = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1";
  const child = origin + ".H" + interval;
  const root = child + ".R1";
  const mod = id => "R_" + id.replaceAll(".", "_");
  const rows = interval === 1 ? all.slice(0, 30) : all.slice(30, 61);
  const cut = interval === 1 ? 16 : 14;
  const groups = [rows.slice(0, cut), rows.slice(cut)];
  const start = interval === 1 ? 0 : 4718592;
  const stops = [start, groups[0].at(-1).end, rows.at(-1).end];
  const totals = groups.map(g => g.reduce((v, a) => v + a.delta, 0));
  const part = parent.match(/def H1 : Prop :=\n([\s\S]*?)\n  part 4718592 = /)[1];
  function equation(left, right, delta, prefix = "part ") {
    return prefix + right + " = " + (left ? prefix + left + " + " : "") + "(" + delta + " : ℤ)";
  }
  const eq = groups.map((g, j) => equation(stops[j], stops[j+1], totals[j]));
  const final = equation(stops[0], stops[2], totals[0] + totals[1]);
  const doc = "/-!\n@tushargupta-hy developed the special-leaf sieve used by @VestigeClub's reduction of\nKhai-Hoan Nguyen-Dang's counterexample. @tharunekam separated the two consecutive\nsieve block sizes, preserving the original clipping convention and signed terms.\n-/";
  const red = ["import OMAReductions." + mod(origin), "", doc, "", "open Finset ArithmeticFunction", "", "namespace OMA." + mod(root), "",
    "/-- Exact signed contribution through the last smaller sieve block. -/","def H1 : Prop :=",part,"  "+eq[0],"",
    "/-- Exact signed contribution of the remaining larger sieve blocks. -/","def H2 : Prop :=",part,"  "+eq[1],"",
    "theorem main : H1 → H2 → OMA."+mod(origin)+".H"+interval+" := by","  intro first second",part,"  change "+eq[0]+" at first","  change "+eq[1]+" at second","  change "+final,"  omega","","end OMA."+mod(root),""].join("\n");
  const local="W844MiddleSlice4_"+interval, scope="W844Interval4_"+interval;
  const at=source.indexOf("namespace "+scope+"\n");if(at<0)throw Error("Missing source interval");
  const base=source.slice(0,at).replace("import OMAReductions."+mod(origin)+"\n","import OMAReductions."+mod(root)+"\n");
  const hp=source.slice(source.indexOf("  have hp (a : ℕ)"),source.indexOf("  change "+local+".PublicPrefix.part",source.indexOf("  have hp (a : ℕ)")));
  if(!hp.includes("part_eq_state"))throw Error("Missing canonical public transporter");
  const children=groups.map((g,j)=>{
    let v=0,left=stops[j];const beginning=left;let last="initialState";
    const lines=["namespace "+scope,"",`abbrev At (a : ℕ) (v : ℤ) : Prop := ${local}.H2MiddleChain.state 30110134441897 31110 2343 175 a = ${local}.H2MiddleChain.state 30110134441897 31110 2343 175 ${beginning} + v`,"",`theorem initialState : At ${beginning} 0 := by simp [At]`,""];
    for(const x of g){
      if(left+x.length*x.blocks!==x.end)throw Error("Nonadjacent original intervals");
      const p=source.indexOf("private theorem delta"+x.end+" :"),q=source.indexOf("\ntheorem m"+x.end+" :",p);
      if(p<0||q<0)throw Error("Missing original numerical proof");
      const delta=source.slice(p,q).trimEnd();
      if(!delta.includes(`runL ${x.length} ${x.blocks} ${left} = (${x.delta} : ℤ)`))throw Error("Changed checkpoint statement");
      v+=x.delta;
      lines.push(delta,"",`theorem m${x.end} : At ${x.end} (${v}) :=`,`  ${local}.W844Large4.midAdvance (A := ${left}) ${x.length} ${x.blocks} (${x.delta}) ${last}`,`    (he := delta${x.end}) (hadd := by omega)`,"");
      last="m"+x.end;left=x.end;
    }
    const canonical = equation(beginning,left,v,local+".PublicPrefix.part 30110134441897 31110 2343 ");
    lines.push("end "+scope,"","theorem OMA.solution : OMA."+mod(root)+".H"+(j+1)+" := by",hp.trimEnd(),"  change "+canonical);
    lines.push(beginning?`  rw [hp ${left}, hp ${beginning}]`:`  rw [hp ${left}]`, beginning?`  exact ${scope}.${last}`:`  simpa only [${scope}.At, ${local}.H2MiddleChain.start, zero_add] using ${scope}.${last}`,"end","");
    return base+lines.join("\n");
  });
  return {root,red,children,groups:groups.map((g,j)=>({start:stops[j],end:stops[j+1],block_count:g.reduce((n,x)=>n+x.blocks,0),sieve_block_length:g[0].length,delta:totals[j],numeric_assertions:g.length})),target:"proofs/"+child+".lean"};
}
const original = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1";
const parent = read("../../../components-partitioned/reductions/" + original + ".lean");
const rows = JSON.parse(read("../checkpoints.json"))["4"];
for (const interval of [1, 2]) {
  const source = read("../fixed-planes/proofs/" + original + ".H" + interval + ".lean");
  const result = splitWindow(parent, source, rows, interval);
  if (result.red !== read("reductions/" + result.root + ".lean")) throw Error("Reduction mismatch");
  for (const [i, child] of result.children.entries()) {
    if (child !== read("proofs/" + result.root + ".H" + (i+1) + ".lean")) throw Error("Child mismatch");
  }
  console.log(JSON.stringify({target: result.target, groups: result.groups}));
}
