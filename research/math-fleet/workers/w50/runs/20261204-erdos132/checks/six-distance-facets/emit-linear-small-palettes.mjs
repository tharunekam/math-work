import { readFileSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";

function build(source, data) {
  const lines = ["import SmallWordPolarization", "", "namespace Erdos132.LinearSmallPalettes",
    "open Erdos132.SmallWordPolarization (Measured grounded)", "open Erdos132.RhombusPolarization (Plane)",
    "", "set_option maxRecDepth 150000", ""];
  const theoremNames = [];
  for (const row of data.rows) {
    if (row.rank === 0) continue;
    const n = row.order;
    const start = source.indexOf("def words"+n+" : List String := [");
    const end = source.indexOf("]",start);
    if (start < 0 || end < 0) throw Error("Missing catalogue word list");
    const block = source.slice(start,end);
    const words = [...block.matchAll(/"([0-5]+)"/g)].map(match => match[1]);
    const word = words[row.index];
    const packed = [...word].reverse().reduce((w, digit) => 8n*w+BigInt(digit), 0n);
    const hue = (i,j) => {
      if (i === j) return "0";
      const a = Math.min(i,j), b = Math.max(i,j);
      return "v "+word[a*(2*n-1-a)/2 + b-a-1];
    };
    let equations;
    if (row.rank === 5) {
      const v = row.integer_nullspace_basis[0];
      const unit = v.indexOf(1);
      if (unit === -1) throw Error("Expected an integer unit square");
      equations = v.flatMap((a,c) => c===unit ? [] : ["v "+c+"="+a+"*v "+unit]);
    } else if (n===12 && row.index===4) {
      equations = ["v 0=3*v 1","v 2=4*v 1","v 3=7*v 1","v 4=9*v 1"];
    } else if ((n===12 && row.index===8) || (n===13 && row.index===1)) {
      equations = ["v 0=3*v 4","v 1=2*v 4","v 2+v 3=4*v 4","v 5=4*v 4"];
    } else if (n===12 && row.index===9) {
      equations = ["v 0=v 4-v 3","v 1=v 5+2*v 3","v 2=3*v 3"];
    } else if (n===12 && row.index===13) {
      equations = ["v 0=2*v 2","v 1=v 4+v 5-v 3"];
    } else {
      throw Error("Missing verified linear profile");
    }
    const name = "ratios"+n+"_"+row.index;
    theoremNames.push(name);
    lines.push("/-- Grounded ratios for order "+n+", catalogue index "+row.index+". -/",
      "theorem "+name+" (p : Fin "+n+" ↪ Plane) (v : Nat → ℝ)",
      "    (observed : Measured "+packed+" p v) :", "    "+equations.join(" ∧ ")+" := by");
    const hyps = [];
    row.independent_equations.forEach(({a,b,c,d,x,y}, i) => {
      const h = "h"+i;
      hyps.push(h);
      const side = j => hue(a,j)+"+"+hue(b,j)+"-"+hue(c,j)+"-"+hue(d,j);
      lines.push("  have "+h+" := grounded observed "+[a,b,c,d,x,y].join(" ")+" (by decide)",
        "  change "+side(x)+"="+side(y)+" at "+h);
    });
    lines.push("  repeat' constructor <;> linarith only ["+hyps.join(",")+"]", "");
  }
  lines.push("end Erdos132.LinearSmallPalettes", "");
  for (const name of theoremNames) lines.push("#print axioms Erdos132.LinearSmallPalettes."+name);
  return lines.join("\n")+"\n";
}

const directory = process.argv[2] ?? ".";
const source = readFileSync(resolve(directory, "SixColourWords.lean"), "utf8");
const data = JSON.parse(readFileSync(resolve(directory, "twelve-thirteen-rhombus-spaces.json"), "utf8"));
writeFileSync(resolve(directory, "LinearSmallPalettes.lean"), build(source,data));
