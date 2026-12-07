/** Verify every inclusion-maximal induced subgraph of the two-colour triangle-free
 * type in the quadratic-residue colouring of K17. Each LP optimum is certified
 * by explicitly feasible primal and dual vectors with equal objective.
 * Execute with node paley_pareto.mjs. */
export function verifyPaleyPareto() {
  const V = Array.from({ length: 17 }, (_, i) => i);
  const residues = new Set([1, 2, 4, 8, 9, 13, 15, 16]);
  const red = (a, b) => residues.has((a + 17 - b) % 17);
  const ranges = n => Array.from({ length: n }, (_, i) => i);
  const sum = xs => xs.reduce((a, b) => a + b, 0);
  function subsets(xs, k) {
    if (k === 0) return [[]];
    const result = [];
    for (let i = 0; i + k <= xs.length; ++i)
      for (const tail of subsets(xs.slice(i + 1), k - 1)) result.push([xs[i], ...tail]);
    return result;
  }
  const old = M => subsets(M, 3).every(([a,b,c]) => red(a,b) !== red(a,c) || red(a,b) !== red(b,c));
  const key = M => [...M].sort((a,b)=>a-b).join(',');
  const must = (x, s) => { if (!x) throw Error(s); };
  const five = [0,1,3,7,8], fivePairs = [[0,1],[0,3],[1,3],[0,7],[1,7],[3,7],[0,8],[1,8],[3,8],[7,8]];
  const rep = [[0,1,3,4],[0,1,4,5],five];
  const orbits = new Map();
  for (const M of rep) for (let a = 1; a < 17; ++a) for (let b = 0; b < 17; ++b) {
    const image = V.map(x => (a*x+b)%17);
    must(new Set(image).size === 17, "affine action is not bijective");
    for (const [x,y] of subsets(V,2))
      must(red(image[x],image[y]) === (residues.has(a) ? red(x,y) : !red(x,y)), "wrong colour action");
    const k = key(M.map(x=>image[x]));
    must(!orbits.has(k) || orbits.get(k).M === M, "orbits intersect");
    orbits.set(k, {M, image});
  }
  // Enumerate all subsets. An old core of size at least six would contain
  // an old six-set; the separate six-set enumeration rules those out.
  must(subsets(V,6).every(M => !old(M)), "larger old set exists");
  const distribution = {};
  const coreRecords = [];
  for (let t=0;t<=5;++t) for (const M of subsets(V,t)) {
    if (!old(M) || V.some(x=>!M.includes(x) && old([...M,x]))) continue;
    const k=key(M), item=orbits.get(k);
    must(item, "missing affine orbit for a maximal old core");
    const M0=item.M, perm=item.image, O=V.filter(x=>!M.includes(x));
    const profileCount=new Set(O.map(x=>M.map(a=>Number(red(x,a))).join(''))).size;
    const E=(M0===five ? fivePairs : subsets(M0,2)).map(([a,b])=>[perm[a],perm[b]]);
    const supports=E.map(([a,b])=>O.filter(x=>red(x,a)===red(a,b) && red(x,b)===red(a,b)));
    const rows=O.map(v=>ranges(E.length).filter(j=>supports[j].includes(v)));
    must(rows.every(row=>row.length>0), "old set failed maximality witness");
    const primal=Array(E.length).fill(0), dual=Array(O.length).fill(0);
    let denominator=1;
    if(M0===five) {
      denominator=2;
      primal.splice(0,primal.length,...[0,1,2,1,1,0,1,2,0,1]);
      const oldOutside=V.filter(x=>!M0.includes(x)), weights=[1,1,1,1,1,1,1,1,0,0,1,0];
      oldOutside.forEach((x,i)=>dual[O.indexOf(perm[x])]=weights[i]);
    } else {
      for(let j=0;j<E.length;++j) {
        const i=rows.findIndex(row=>row.length===1 && row[0]===j);
        if(i>=0) { primal[j]=1;dual[i]=1; }
      }
    }
    must(rows.every(row=>sum(row.map(j=>primal[j]))>=denominator), "infeasible cover");
    must(supports.every(U=>sum(U.map(v=>dual[O.indexOf(v)]))<=denominator), "infeasible packing");
    must(sum(primal)===sum(dual), "fractional duality gap");
    let integral=E.length+1, opt=0;
    for(let m=0;m<(1<<E.length);++m) {
      const x=ranges(E.length).map(j=>(m>>j)&1), cost=sum(x);
      if(cost>integral || rows.some(r=>r.every(j=>x[j]===0))) continue;
      if(cost<integral){integral=cost;opt=0;}
      ++opt;
    }
    const q={coreSize:t,profiles:profileCount,twiceFractional:2*sum(primal)/denominator,integral,optimalIntegralCovers:opt};
    const tag=JSON.stringify(q);
    distribution[tag]=(distribution[tag]??0)+1;
    coreRecords.push({vertices:M,...q});
  }
  must(orbits.size===476 && coreRecords.length===476, "incomplete maximal-core census");
  const groups=Object.entries(distribution).map(([s,multiplicity])=>({...JSON.parse(s),multiplicity}));
  const profileMinimum=Math.min(...groups.map(g=>g.profiles));
  const twiceFractionalMinimum=Math.min(...groups.map(g=>g.twiceFractional));
  must(groups.every(g=>g.profiles>profileMinimum || g.twiceFractional>twiceFractionalMinimum),"unexpected common minimizer");
  return {colouring:"Paley(17)",totalMaximalOldCores:coreRecords.length,profileMinimum,twiceFractionalMinimum,
    simultaneousMinimizers:0,groups:groups.sort((a,b)=>a.profiles-b.profiles)};
}

console.log(JSON.stringify(verifyPaleyPareto(),null,2));
