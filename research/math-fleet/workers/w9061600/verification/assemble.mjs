import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

function assemble(modules) {
  const out = ["import OMAReductions.R_oeis_a075788_R1_H3_R1", "import Mathlib", ""];
  for (const [name, raw] of modules) {
    let s = raw.replace(/^import .*\n/gm, "").replace(/^#print axioms .*\n?/gm, "").trim();
    if (name === "CubicOrder") {
      s = s.replace("@[ext] structure Cubic", "structure Cubic").replace(
        "namespace Cubic\n",
        "namespace Cubic\n\ntheorem coord_ext {x y : Cubic} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by\n  cases x\n  cases y\n  congr\n"
      );
    }
    if (name === "CubicOrder" || name === "CubicLift") s = s.replaceAll("Cubic.ext", "Cubic.coord_ext");
    if (name === "CubicLift") {
      s = s.replace(/^set_option (maxRecDepth 65536|maxHeartbeats 0)\n/gm, "");
      s = s.replace(/^(?=(?:private )?(?:theorem|def) )/gm, "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 0 in\n");
    }
    if (name === "Elementary") {
      s = s.replace(/theorem common_divisor_eq_one[\s\S]*?(?=theorem unweighted_cube)/, "");
      s = s.replace(/theorem negative_integral_point[^\n]*\n/, "");
    }
    out.push(s, "");
  }
  return out.join("\n");
}

const order = ["Elementary","CubicOrder","CubicFundamental","CubicLift","Thue82","ReducedFormBox","Gauss82","QuadraticBridge","QuadraticUnits","SmallNormDescent","UnitExclusion","Composition"];
const modules = order.map(name => {
  const path = fileURLToPath(new URL("../research/" + name + ".lean", import.meta.url));
  return [name, readFileSync(path, "utf8")];
});
process.stdout.write(assemble(modules));
