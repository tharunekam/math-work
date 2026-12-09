// Reconstruct each exceptional prime-residue multiset independently of its integer example.
export function secondaryTerm(profileTable) {
  const out = [];
  for (const [rowText, entries] of Object.entries(profileTable.final_profiles)) {
    const row = Number(rowText);
    for (const entry of entries) {
      let residues = new Set([1]);
      for (const q of entry.residues) {
        const products = [...residues].map(d => d*q % 19);
        residues = new Set([...residues,...products]);
      }
      const scales = new Set([...residues].flatMap(d => [d,2*d%19,4*d%19]));
      const caught = [...scales].some(d => scales.has(19-d) || scales.has(19-d*row%19));
      if (!caught) out.push({row, factors:entry.residues, residues:[...residues].sort((a,b)=>a-b)});
    }
  }
  const counts = Array(7).fill(0);
  for(const a of out) counts[a.factors.length]++;
  const top = out.filter(x => x.factors.length === 6);
  if(out.length!==38 || top.length!==1 || top[0].factors.join()!=="2,2,2,10,10,10") throw Error("profile census changed");
  return {noncubic_profiles:out.length,profile_count_by_multiplicity:counts,unique_top_profile:top[0],
    leading_denominator:String(36n*18n**6n),profiles:out};
}
if (typeof process !== "undefined" && import.meta.url.endsWith(process.argv[1])) {
  const {readFileSync} = await import("node:fs");
  const input = JSON.parse(readFileSync(new URL("./exact-profiles.json",import.meta.url),"utf8"));
  console.log(JSON.stringify(secondaryTerm(input),null,2));
}
