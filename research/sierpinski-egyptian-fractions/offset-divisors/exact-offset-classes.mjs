// Derive the exact maximal residue sets for the fixed offset x = 4n, p = 20n - 19.
export function classify() {
  const rows = [1, 2, 7, 8, 10, 11, 12];
  const residues = m => Array.from({ length: 18 }, (_, i) => i + 1).filter(q => (m & (1 << q)) !== 0);
  const prime = (q) => q >= 2 && !Array.from({length: Math.floor(Math.sqrt(q)) - 1}, (_, i) => i + 2).some(d => q % d === 0);
  const witnessPrime = Array.from({length:19}, (_, r) => { for (let q=2;q<200;q++) if (q%19===r && prime(q)) return q; });
  const key = (m,r) => m*19+r;
  const queue = [{mask:2,row:1,factors:[]}];
  const seen = new Set([key(2,1)]);
  for (let i=0; i<queue.length; ++i) {
    const { mask, row, factors } = queue[i];
    for (let q=1; q<19; ++q) {
      const next = residues(mask).reduce((m,d) => m | (1 << (d*q%19)),mask);
      const row2 = row*q%19;
      const id = key(next,row2);
      if (seen.has(id)) continue;
      seen.add(id);
      queue.push({mask:next,row:row2,factors:[...factors,witnessPrime[q]]});
    }
  }
  const fails = ({mask,row}) => {
    if (!rows.includes(row)) return false;
    const scaling = new Set(residues(mask).flatMap(r => [r,2*r%19,4*r%19]));
    return [...scaling].every(r => !scaling.has(19-r) && !scaling.has(19-row*r%19));
  };
  const failures = queue.filter(fails);
  const maximal = [];
  for (const row of rows) {
    const choices = failures.filter(x => x.row === row);
    for (const s of choices) {
      if (choices.some(t => t.mask !== s.mask && (t.mask & s.mask) === s.mask)) continue;
      const n = s.factors.reduce((u,v) => u*BigInt(v),1n);
      const divs = new Set([1n]);
      for (const q of s.factors) for (const d of [...divs]) divs.add(d*BigInt(q));
      const realized = [...new Set([...divs].map(d=>Number(d%19n)))].sort((a,b)=>a-b);
      if (realized.join()!==residues(s.mask).join() || Number(n%19n)!==row) throw Error("bad extremal witness");
      maximal.push({row,divisor_residues:realized,prime_factors:s.factors,n:String(n)});
    }
  }
  if (queue.length!==3107 || failures.length!==23 || maximal.length!==8) throw Error("closure changed");
  return {reachable_row_and_divisor_sets:queue.length,distinct_divisor_sets:new Set(queue.map(x=>x.mask)).size,
    exceptional_sets:failures.length,exceptional_by_row:Object.fromEntries(rows.map(r=>[r,failures.filter(x=>x.row===r).length])),maximal};
}
if (typeof process !== "undefined" && import.meta.url.endsWith(process.argv[1])) console.log(JSON.stringify(classify(),null,2));
