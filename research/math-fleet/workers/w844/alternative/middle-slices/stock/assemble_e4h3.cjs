"use strict";
function assembleJoined(prerequisite,oldProof,prefix,events,joined,prepared,adapter){
  const local="W844MiddleSlice4_3",original="W844MiddlePartitions4";
  const rebound=s=>s.replaceAll(original,local);
  const strip=s=>s.split("\n").filter(l=>!l.startsWith("import ")&&!l.startsWith("#print axioms ")).join("\n").trim();
  const stripExamples=s=>s.slice(0,s.indexOf("/-- Equal prefix endpoints cancel"))+"\nend W844.JoinedSlices\n";
  const imports=oldProof.split("\n").filter(l=>l.startsWith("import ")).join("\n");
  const marker="\nend W844MiddlePartitions4\n\nnamespace OMA.";
  const cut=prerequisite.indexOf(marker);
  if(cut<0)throw Error("Missing end of exact prerequisite arithmetic");
  const okStart=oldProof.indexOf("section\nopen Finset ArithmeticFunction H2Masks H2MiddleRange H2MiddleTotal H2MiddleSweep\n");
  const okEnd=oldProof.indexOf("\nend "+local+"\n",okStart);
  if(okStart<0||okEnd<okStart)throw Error("Missing verified clipped-sum bridge");
  const localCore=strip(rebound(prerequisite.slice(0,cut)))+"\n\n"+oldProof.slice(okStart,okEnd)+"\nend "+local;
  let tail=oldProof.slice(oldProof.indexOf("namespace W844Interval4_3\n"));
  let count=0;
  tail=tail.replace(/(private theorem delta\d+ : W844MiddleSlice4_3\.W844Large4\.runL (\d+) (\d+) (\d+) = \(-?\d+ : ℤ\) := by)\n  set_option/g,
    (_,initial,w,n,a)=>{count++;return initial+`\n  rw [← ${local}.Joined.run_eq ${w} ${n} ${a}]\n  set_option`});
  if(count!==30||!tail.includes("theorem OMA.solution"))throw Error("Missing individual numeric checks");
  const artifacts=[strip(prefix),strip(events.slice(0,events.indexOf('theorem two_factors_below_cut'))+'end W844.RowEvents\n'),strip(stripExamples(joined)),localCore,strip(rebound(prepared)),strip(rebound(adapter)),strip(tail)];
  return {source:imports+"\nimport Mathlib\n\n/-!\n# Exact middle interval from 26,214,400 through 226,492,416\n\nThe signed-prefix calculation combines the two ordered cutoff lists and keeps the periodic sieve data for all segments of each width. The original prime sieve is due to @tushargupta-hy. @tharunekam specialized the signed intervals for @VestigeClub’s reduction of Khai-Hoan Nguyen-Dang’s counterexample.\n-/\n\n"+artifacts.map(x=>"section\n"+x+"\nend").join("\n\n")+"\n",count};
}

if (require.main === module) {
  const fs = require('node:fs'), path = require('node:path');
  const read = p => fs.readFileSync(path.resolve(__dirname, p), 'utf8');
  const name = 'OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H3.lean';
  const parent = name.replace(/\.H3\.lean$/, '.lean');
  const data = assembleJoined(read('../reductions/' + parent), read('../../../components-partitioned/proofs/' + name),
    read('../PrefixSlices.lean'), read('../../meissel/RowEvents.lean'), read('../JoinedSlices.lean'),
    read('../prepared/Prepared4.lean'), read('../prepared/Joined4.lean'));
  if (data.source !== read(name)) throw Error('Rebuilt source differs');
  console.log(JSON.stringify({checkpoints:data.count, utf8_bytes:Buffer.byteLength(data.source,'utf8')}));
}
