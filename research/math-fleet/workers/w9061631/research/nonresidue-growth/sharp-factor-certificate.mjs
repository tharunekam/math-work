// Reconstruct the residue-state certificate and verify full divisors of the sharp examples.
export function certificate() {
  const rows = {
    1:[1,2,4,5,7,8,10,11,12], 2:[1,2,4,5,8,10], 7:[1,7,11], 8:[1,2,4,8],
    10:[1,2,4,5,10,12], 11:[1,7,11], 12:[1,5,10,12]
  };
  const cubeRoots = new Set([1,7,11]);
  const cell = [];
  for (const [row, allowed] of Object.entries(rows)) {
    const states = new Map([[2,0]]);
    let frontier = [[2,0]];
    const allowMask = allowed.reduce((n,r) => n | (1<<r),0);
    while (frontier.length) {
      const next = [];
      for (const [mask,rank] of frontier) for (const q of allowed) {
        if (cubeRoots.has(q)) continue;
        let grew = mask;
        for (const r of allowed) if ((mask>>r)&1) grew |= 1<<((r*q)%19);
        if ((grew & ~allowMask) !== 0) continue;
        if (!states.has(grew) || states.get(grew)<rank+1) {
          states.set(grew,rank+1);
          next.push([grew,rank+1]);
        }
      }
      frontier = next;
    }
    for (const [mask,rank] of states)
      cell.push({row:Number(row),mask,rank, residues:allowed.filter(r=>(mask>>r)&1)});
  }
  for (const c of cell) {
    let encoded = 0n;
    for (let q=0; q<19; q++) {
      let code = 0;
      if (!cubeRoots.has(q)) {
        const forbidden=c.residues.find(r=>!rows[c.row].includes(q*r%19));
        if (forbidden !== undefined) code=cell.length+forbidden;
        else {
          const mask=c.residues.reduce((m,r)=>m|(1<<(r*q%19)),c.mask);
          code=cell.findIndex(s=>s.row===c.row && s.mask===mask);
          if (code<0 || cell[code].rank<=c.rank) throw Error("missing strictly increasing transition");
        }
      }
      encoded += BigInt(code) << BigInt(7*q);
    }
    c.encoded=encoded.toString();
  }
  const sharpExamples = {1:[2,2,2,29,29,29],2:[2,2,2,29,29],7:[7],8:[2,2,2],
    10:[2,2,29,29,29],11:[11],12:[29,29,29]};
  const examples={};
  for (const [k,fs] of Object.entries(sharpExamples)) {
    const n=fs.reduce((u,v)=>u*v,1);
    if(n%19!==Number(k)) throw Error("endpoint");
    const ds=[];
    for(let d=1;d*d<=n;d++) if(n%d===0) {ds.push(d);if (d*d!==n) ds.push(n/d);}
    ds.sort((u,v)=>u-v);
    if(!ds.every(d=>rows[k].includes(d%19))) throw Error("forbidden divisor");
    const count=fs.filter(f=>!cubeRoots.has(f%19)).length;
    const limit=Math.max(...cell.filter(c=>c.row===Number(k)).map(c=>c.rank));
    if(limit!==count) throw Error("sharpness");
    examples[k]={n,prime_factors:fs,positive_divisors:ds,non_cubic_factors:count,rank_limit:limit};
  }
  return {rows,cell,examples};
}
if (import.meta.url === new URL(process.argv[1], 'file:').href) {
  process.stdout.write(JSON.stringify(certificate(),null,2)+'\n');
}
