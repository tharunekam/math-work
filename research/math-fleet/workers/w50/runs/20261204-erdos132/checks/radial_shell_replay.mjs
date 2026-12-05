function audit() {
  const orbit = 4;
  function sites(radii, mask) {
    const out = [];
    for (let r = 0; r < radii.length; ++r)
      for (let j = 0; j < orbit; ++j)
        if ((mask & (1 << (orbit * r + j))) !== 0) out.push([radii[r], j]);
    return out;
  }
  function shellSizes(A) {
    const c = new Map();
    for (const [r] of A) c.set(r, (c.get(r) || 0) + 1);
    return c;
  }
  function regularFamily(code) {
    const A = [];
    const sizes = [0, 1, 2, 4];
    for (let r = 1; r <= 3; ++r) {
      const c = sizes[code % sizes.length];
      code = Math.floor(code / sizes.length);
      for (let j = 0; j < c; ++j) A.push([r, j * orbit / c]);
    }
    return A;
  }
  function check(A, B) {
    const sizesA = shellSizes(A), sizesB = shellSizes(B);
    const keys = new Map(), signatures = new Set(), phases = new Map();
    for (const [r, a] of A) for (const [s, b] of B) {
      const key = Math.min(r,s) + ',' + Math.max(r,s);
      keys.set(key, Math.max(keys.get(key) || 0, sizesA.get(r), sizesB.get(s)));
      const e = (b - a + orbit) % orbit;
      const sig = (r*r+s*s) + '|' + r*s + '|' + e;
      signatures.add(sig);
      const fiber = phases.get(key) || new Set();
      fiber.add(e);
      phases.set(key,fiber);
    }
    const bound = [...keys.values()].reduce((x,y) => x+y,0);
    const defects = [...keys].filter(([k,c]) => phases.get(k).size < c);
    if (defects.length || bound > signatures.size) throw Error('shell lower bound');
    const common = [...sizesA.keys()].filter(r => sizesB.has(r)).length;
    const product = sizesA.size*sizesB.size;
    const maxSides = Math.max(A.length*sizesB.size,B.length*sizesA.size);
    const earlier = Math.max(Math.min(A.length,B.length),product-common*(common-1)/2,
      common ? Math.ceil(maxSides/2) : maxSides, Math.max(A.length,B.length) && product ? Math.max(A.length,B.length) : 0);
    return {bound,count:signatures.size,edges:A.length*B.length,earlier};
  }
  const stats = {};
  for (const [kind,limit,model] of [
    ['arbitrary_roots_of_four',256,i=>sites([1,2],i)],
    ['regular_divisibility_chain',64,regularFamily]
  ]) {
    const report = {templates:limit,pairs:0,edges:0,exact:0,strict_improvements:0};
    const As=Array.from({length:limit},(_,i)=>model(i));
    for (const A of As) for (const B of As) {
      const x=check(A,B);
      ++report.pairs;
      report.edges+=x.edges;
      if (x.bound===x.count) ++report.exact;
      if (x.bound>x.earlier) ++report.strict_improvements;
      if (kind==='regular_divisibility_chain' && x.bound!==x.count) throw Error('sharpness');
    }
    stats[kind]=report;
  }
  return stats;
}
console.log(JSON.stringify(audit(), null, 2));
