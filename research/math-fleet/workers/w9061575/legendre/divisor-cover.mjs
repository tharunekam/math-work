// A witness for a common divisor of three one-based prime ranks can be rescaled.
function gcd(a,b) {
  while (b !== 0) [a,b]=[b,a%b];
  return a;
}

export function divisorCover(rows) {
  const triples=new Map();
  for (const w of rows) {
    const key=[w.p,w.q,w.s].join(",");
    const ranks=[w.n*w.k,w.n*w.i,w.n*w.j];
    triples.set(key,{p:w.p,q:w.q,s:w.s,ranks,g:gcd(ranks[0],gcd(ranks[1],ranks[2]))});
  }
  const seeds=[...triples.values()];
  const forced=new Set();
  for (const {n} of rows) {
    const compatible=seeds.filter(t=>t.g%n===0);
    if(compatible.length===0) throw Error("missing n="+n);
    if(compatible.length===1) forced.add(compatible[0]);
  }
  if(forced.size!==42) throw Error("unexpected minimum seed count");
  return rows.map(({n})=>{
    const t=[...forced].find(t=>t.g%n===0);
    if(!t) throw Error("forced seeds do not cover n="+n);
    const [k,i,j]=t.ranks.map(r=>r/n);
    if(!(Number.isSafeInteger(k)&&Number.isSafeInteger(i)&&Number.isSafeInteger(j)
       && k>=1 && i>=1 && i<j && t.s+2===t.p*t.q)) throw Error("invalid scaled witness");
    return {n,k,i,j,p:t.p,q:t.q,s:t.s};
  });
}

export function solutionTail(rows) {
  const out=[
    "/-- The 86 positive indices from the accepted finite reduction. -/",
    "theorem solution86 : OMA.R_oeis_a257926_R1.H1 := by",
    "  intro n hn hm",
    "  interval_cases n",
  ];
  for(const {n,k,i,j,p,q,s} of rows) {
    out.push("  · refine ⟨"+[k,i,j].join(", ")+", by decide, by decide, by decide, ?_⟩",
      "    change prime "+(n*k)+" + 2 = prime "+(n*i)+" * prime "+(n*j),
      "    rw [ranked_"+s+", ranked_"+p+", ranked_"+q+"]");
  }
  out.push("", "end A257926Finite.Legendre", "",
    "theorem OMA.solution : OMA.R_oeis_a257926_R1.H1 := A257926Finite.Legendre.solution86", "");
  return out.join("\n");
}
