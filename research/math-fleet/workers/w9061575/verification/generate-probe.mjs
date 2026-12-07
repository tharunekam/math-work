// Print one closed kernel benchmark drawn from the independent witness table.
// Examples: node generate-probe.mjs 219187 > Probe.lean
//           node generate-probe.mjs 258678281 > Probe.lean
import {readFileSync} from "node:fs";

const rows=JSON.parse(readFileSync(new URL("../search/witnesses.json",import.meta.url),"utf8"));
const x=Number(process.argv[2]);
const candidates=new Map(rows.flatMap(w=>[[w.p,w.i*w.n],[w.q,w.j*w.n],[w.s,w.k*w.n]]));
if (!candidates.has(x)||x<200000)throw Error('select a large witness prime');
let a=-5;
for(let p=2;p*p<=x;p++){
  let isPrime=true;
  for(let d=2;d*d<=p;d++)if(p%d===0){isPrime=false;break;}
  if(isPrime)a++;
}
console.log(`import Eval
import Data
import PrefixData

namespace A257926Finite.Legendre

private def probeSmall (n : ℕ) : ℕ := A257926Finite.PrefixData.primePrefix (n+1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem probe_${x} :
    evalPhi cutoff wheel probeSmall 200000 ${a} ${x} + probeSmall (cutoff ${a}) - 1 = ${candidates.get(x)} := by
  decide +kernel

end A257926Finite.Legendre`);
