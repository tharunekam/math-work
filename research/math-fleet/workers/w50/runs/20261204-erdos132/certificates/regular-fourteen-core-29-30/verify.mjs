import {axisFinite, observerGrid} from './polygon-shared.mjs';

function paletteSearch(model) {
  const sites = model.options;
  const adjacency = Array.from({length: sites.length}, () => new Set());
  let pairCount = 0;
  function addLength(labels, value) {
    if (!model.pal.has(value) && !labels.includes(value)) labels.push(value);
  }
  for (let i = 0; i < sites.length; i++) {
    for (let j = i + 1; j < sites.length; j++) {
      const labels = sites[i].novel.slice();
      for (const value of sites[j].novel) addLength(labels, value);
      addLength(labels, model.squared(sites[i], sites[j]));
      if (labels.length <= 7) {
        adjacency[i].add(j);
        adjacency[j].add(i);
        pairCount++;
      }
    }
  }
  const order = sites.map((_,i) => i).sort((a,b) => adjacency[b].size-adjacency[a].size);
  let maximum = 0;
  let nodes = 0;
  let witness = [];
  function visit(pool, chosen, palette) {
    nodes++;
    if (chosen.length > maximum) { maximum = chosen.length; witness = chosen.slice(); }
    for (let start = 0; start < pool.length; start++) {
      if (chosen.length + pool.length - start <= maximum) break;
      const i = pool[start];
      const extended = palette.slice();
      for (const color of sites[i].novel) addLength(extended, color);
      for (const j of chosen) addLength(extended, model.squared(sites[i],sites[j]));
      if (extended.length > 7) continue;
      const next = pool.slice(start+1).filter(j => adjacency[i].has(j));
      visit(next,[...chosen,i],extended);
    }
  }
  visit(order,[],[]);
  return {finiteAxialSites: sites.length, adjacencyEdges: pairCount, searchNodes: nodes,
          finiteUpperBound: maximum,
          finiteWitness: witness.map(i => ({axis:sites[i].a,scalar:sites[i].b})),
          newPaletteSizes: sites.reduce((result,site) => {
            result[site.novel.length] = (result[site.novel.length] || 0) + 1;
            return result;
          },{}),
          compatibilityChecks: model.stats, badResultants: model.bad};
}

// Each element is x+p*y in the fixed basis 1,sqrt(nonresidue).
// All intermediate machine integers here are exact (p=20021).
function freeRadii(model) {
  const p = model.p, t = model.n;
  const mod = a => (a % p + p) % p;
  function power(a,k) {
    let result = 1;
    while (k > 0) {
      if (k % 2) result = result*a % p;
      a = a*a % p;
      k = Math.floor(k/2);
    }
    return result;
  }
  const pack = (x,y) => mod(x)+p*mod(y);
  const real = u => u % p;
  const imag = u => Math.floor(u/p);
  const add = (u,v) => pack(real(u)+real(v),imag(u)+imag(v));
  const sub = (u,v) => pack(real(u)-real(v),imag(u)-imag(v));
  const mul = (u,v) => pack(real(u)*real(v)+model.nr*imag(u)*imag(v),
                            real(u)*imag(v)+imag(u)*real(v));
  const root = new Int32Array(p).fill(-1);
  for (let i=0;i<p;i++) root[i*i%p]=i;
  const inverseNonsquare = power(model.nr,p-2);
  function solve(A,B,C) {
    const delta = mod(B*B-4*A*C);
    const radical = root[delta]===-1 ? pack(0,root[mod(delta*inverseNonsquare)]) : root[delta];
    if (mul(radical,radical)!==delta) throw Error('invalid square root');
    const denominator = power(mod(2*A),p-2);
    if (!denominator) throw Error('vanishing leading coefficient');
    const roots = [mul(denominator,add(mod(-B),radical)),mul(denominator,sub(mod(-B),radical))];
    for (const x of roots)
      if (add(add(mul(A,mul(x,x)),mul(B,x)),C)!==0) throw Error('invalid quadratic root');
    return roots;
  }
  const cosine = i => mod(power(model.root,(i+2*t)%(2*t))+power(model.root,(2*t-i)%(2*t)));
  const unitChord = mod(2-cosine(2)), old = [...model.pal];
  const cosines = [...new Set(model.base.map(v => mul(v.b,cosine(1-v.a))))];
  const candidates = new Set();
  for (const chord of old)
    for (const r of solve(unitChord,0,mod(-chord))) candidates.add(r);
  for (const c of cosines)
    for (const r of solve(mod(unitChord-1),c,p-1)) candidates.add(r);
  const compatible = [];
  const newChords = r => model.base.map(v=>model.squared({a:1,b:r},v));
  for (const r of candidates) {
    const palette = new Set([...old,...newChords(r)]);
    if (old.every(d=>palette.has(mul(d,mul(r,r))))) compatible.push(r);
  }
  const halfGrid = new Set([...old,...newChords(1)]);
  const finiteOnHalfGrid = model.options.filter(v=>v.novel.every(d=>halfGrid.has(d)));
  if (old.some(d=>newChords(1).includes(d)) || old.some(d=>newChords(p-1).includes(d)))
    throw Error('old chord and half-angle chord collide at a unit scalar');
  return {old, firstScaledChord:unitChord, oddCosines:cosines, newAtUnit:newChords(1),
    numberFirstRoots:candidates.size, allowedScalarResidues:compatible,
    candidatesWithHalfGridPalette:finiteOnHalfGrid.length};
}

const rules = [[14,-1,20021,113,4],[15,0,20011,151,6]];
const proof = {};
for (const [order,missing,axisPrime,threePinPrime,expect] of rules) {
  const cartesian = observerGrid(order,threePinPrime,false);
  if (cartesian.top >= 7) throw Error('nonaxial outsider survives');
  const model = axisFinite(order,false,missing,axisPrime,7);
  if (model.bad.length) throw Error('unexpected modular collision among radial roots');
  const finite = paletteSearch(model);
  if (finite.finiteUpperBound!==expect) throw Error('unexpected finite maximum');
  proof[order] = {order,missing,axisPrime,threePinPrime,cartesian,finite};
  if (order===14) {
    const free = freeRadii(model);
    if (free.allowedScalarResidues.sort((a,b)=>a-b).join(',')!=='1,20020' ||
        free.candidatesWithHalfGridPalette!==0) throw Error('unexpected free-radius exception');
    proof[order].free=free;
  }
}
console.log(JSON.stringify(proof,null,2));
