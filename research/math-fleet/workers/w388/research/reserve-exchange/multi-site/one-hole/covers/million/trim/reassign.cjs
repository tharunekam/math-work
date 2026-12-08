// Deterministic search for an explicit primorial gap from an existing residue vector.
// The final numerical certificate only requires verifying the resulting vector.
function primeList(limit) {
  const composite = new Uint8Array(limit + 1);
  const primes = [];
  for (let p = 2; p <= limit; p++) {
    if (composite[p]) continue;
    primes.push(p);
    for (let n = p * p; n <= limit; n += p) composite[n] = 1;
  }
  return primes;
}
function randomizer(seed) {
  let x = seed | 0;
  return () => {
    x ^= x << 13;
    x ^= x >>> 17;
    x ^= x << 5;
    return (x >>> 0) / 4294967296;
  };
}
function shuffle(list, random) {
  for (let j = list.length - 1; j > 0; --j) {
    const i = Math.floor(random() * (j + 1));
    [list[i], list[j]] = [list[j], list[i]];
  }
}
function mod(n, p) {
  const r = n % p;
  return r < 0 ? r + p : r;
}
function inspect(v, primes) {
  if (v.prime_count !== primes.length || v.residues.length !== primes.length ||
      primes.at(-1) !== v.last_prime) throw Error("prime list mismatch");
  const counts = new Uint16Array(v.gap + 1);
  const owner = new Uint16Array(v.gap + 1);
  for (let i = 0; i < primes.length; i++) {
    const p = primes[i], a = v.residues[i];
    if (!Number.isInteger(a) || a < 0 || a >= p) throw Error("invalid residue");
    for (let n = a; n <= v.gap; n += p) { counts[n]++; owner[n] = i; }
  }
  const privateCounts = new Uint32Array(primes.length);
  let incidence = 0, single = 0, maximum = 0;
  for (let n = 0; n <= v.gap; n++) {
    const c = counts[n];
    if (!v.partial && ((c === 0) !== (n === 0 || n === v.gap))) throw Error("invalid gap at " + n);
    incidence += c;
    if (c === 1) { single++; privateCounts[owner[n]]++; }
    maximum = Math.max(maximum, c);
  }
  return { counts, privateCounts, census: { cutoff: v.last_prime, count: primes.length,
    gap: v.gap, interior: v.gap - 1, incidence, single, maximum } };
}
function extend(v, primes, residues, left, right) {
  const covered = n => primes.some((p, i) => mod(n, p) === residues[i]);
  while (covered(left)) left--;
  while (covered(right)) right++;
  return { ...v, gap: right - left, residues: residues.map((a,i) => mod(a - left, primes[i])) };
}
function refillFlanks(v, primes, seed) {
  const { counts, privateCounts } = inspect(v, primes);
  const candidates = primes.map((p,i) => i).filter(i => !privateCounts[i]);
  shuffle(candidates, randomizer(seed));
  const spare = [];
  for (const i of candidates) {
    const p = primes[i], a = v.residues[i];
    let redundant = true;
    for (let n = a; n <= v.gap; n += p) if (counts[n] === 1) { redundant = false; break; }
    if (redundant) {
      spare.push(i);
      for (let n = a; n <= v.gap; n += p) counts[n]--;
    }
  }
  if (!spare.length) return v;
  const span = Math.max(4000, 60 * spare.length + 500);
  const left = new Uint8Array(span), right = new Uint8Array(span), skip = new Set(spare);
  for (let i = 0; i < primes.length; i++) {
    if (skip.has(i)) continue;
    const p = primes[i], a = v.residues[i];
    for (let x = mod(-a,p); x < span; x += p) left[x] = 1;
    for (let x = mod(a-v.gap,p); x < span; x += p) right[x] = 1;
  }
  const L = [], R = [];
  for (let x = 0; x < span; x++) {
    if (!left[x]) L.push(-x);
    if (!right[x]) R.push(v.gap+x);
  }
  if (L.length <= spare.length || R.length <= spare.length) throw Error("increase flank range");
  let best = -1, cut = 0;
  for (let j = 0; j <= spare.length; j++) {
    const width = R[spare.length-j] - L[j];
    if (width > best) { best = width; cut = j; }
  }
  const sites = L.slice(0,cut).concat(R.slice(0,spare.length-cut));
  const residues = v.residues.slice();
  for (let j = 0; j < sites.length; j++) residues[spare[j]] = mod(sites[j],primes[spare[j]]);
  return extend(v, primes, residues, L[cut], R[spare.length-cut]);
}
function freeRows(v, primes, seed, fractions, iterationCap = 0) {
  const random = randomizer(seed);
  const { counts, privateCounts } = inspect(v, primes);
  const selected = [];
  for (let i = 0; i < primes.length; i++) {
    const p = primes[i], c = privateCounts[i];
    if (p*p <= v.gap + 1) continue;
    if (c <= 1 || (c === 2 && random() < fractions[0]) || (c === 3 && random() < fractions[1]) ||
        (c === 4 && fractions.length > 2 && random() < fractions[2]) ||
        (c === 5 && fractions.length > 3 && random() < fractions[3]) ||
        (c > 5 && iterationCap && c <= iterationCap)) {
      selected.push(i);
      for (let x = v.residues[i]; x <= v.gap; x += p) counts[x]--;
    }
  }
  let vacant = [];
  for (let x = 0; x <= v.gap; x++) if (!counts[x]) vacant.push(x);
  const oldVacant = vacant.length, residues = v.residues.slice();
  let free = selected.slice(), stamp = 0;
  const age = new Int32Array(primes.at(-1) + 1), hist = new Uint16Array(age.length);
  for (const threshold of [10,8,7,6,5,4,3]) {
    shuffle(free,random);
    const keep = [];
    for (const i of free) {
      ++stamp;
      const p = primes[i];
      let best = 0, a = 0, ties = 0;
      for (const x of vacant) {
        const t = x % p;
        if (age[t] !== stamp) { age[t] = stamp; hist[t] = 0; }
        const h = ++hist[t];
        if (h > best) { best = h; a = t; ties = 1; }
        else if (h === best && h >= threshold && random() * ++ties < 1) a = t;
      }
      if (best < threshold) { keep.push(i); continue; }
      residues[i] = a;
      vacant = vacant.filter(x => x % p !== a);
    }
    free = keep;
  }
  return { vacant, free, residues, selected: selected.length, oldVacant };
}
function pairGraph(phase, primes, width) {
  const {vacant, free} = phase, n = vacant.length;
  const primeRow = new Int32Array(primes.at(-1) + 1);
  free.forEach((id,j) => { primeRow[primes[id]] = 1 + j; });
  const factor = new Uint32Array(width + 1);
  for (let p = 2; p <= width; p++) if (!factor[p])
    for (let m = p; m <= width; m += p) factor[m] = p;
  const edges = [], adj = Array.from({length:n + free.length}, () => []);
  for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) {
    const p = factor[vacant[i] - vacant[j]], row = primeRow[p];
    if (!row) continue;
    const id = edges.length, v = n + row - 1;
    edges.push([i,j,v]); adj[i].push(id); adj[j].push(id); adj[v].push(id);
  }
  return { edges, adj };
}
function initialMatching(graph, seed) {
  const { edges, adj } = graph, random = randomizer(seed);
  const live = new Uint8Array(edges.length); live.fill(1);
  const deg = Int32Array.from(adj.map(list => list.length));
  const bins = Array.from({length:Math.max(...deg)+1}, () => new Set());
  for (let i = 0; i < deg.length; i++) if (deg[i]) bins[deg[i]].add(i);
  const matched = [];
  for (;;) {
    let d = 1;
    while (d < bins.length && !bins[d].size) d++;
    if (d === bins.length) return matched;
    const v = bins[d].values().next().value;
    let best = -1, score = -Infinity;
    for (const t of adj[v]) if (live[t]) {
      const candidate = random() * .7 - edges[t].reduce((s,x) => s + Math.log(deg[x]+.5),0);
      if (candidate > score) { best = t; score = candidate; }
    }
    if (best < 0) throw Error("inconsistent pair graph");
    matched.push(best);
    for (const x of edges[best]) for (const t of adj[x]) if (live[t]) {
      live[t] = 0;
      for (const v of edges[t]) {
        bins[deg[v]].delete(v); deg[v]--;
        if (deg[v]) bins[deg[v]].add(v);
      }
    }
  }
}
function improve(graph, initial, seed) {
  const { edges, adj } = graph, random = randomizer(seed);
  const chosen = new Set(initial), owner = new Int32Array(adj.length); owner.fill(-1);
  for (const t of chosen) for (const v of edges[t]) owner[v] = t;
  const disjoint = (i,j) => !edges[i].some(v => edges[j].includes(v));
  function replace(remove, add) {
    for (const t of remove) {
      if (!chosen.delete(t)) throw Error("bad matching removal");
      for (const v of edges[t]) owner[v] = -1;
    }
    for (const t of add) {
      chosen.add(t);
      for (const v of edges[t]) {
        if (owner[v] >= 0) throw Error("matching intersection");
        owner[v] = t;
      }
    }
  }
  for (let round = 0; round < 26; ++round) {
    const single = new Map(), dual = new Map();
    const offset = Math.floor(random()*Math.max(1,edges.length));
    for (let j = 0; j < edges.length; j++) {
      const t = (j+offset)%edges.length;
      if (chosen.has(t)) continue;
      const conflicts = [...new Set(edges[t].map(v => owner[v]).filter(x => x >= 0))];
      if (!conflicts.length) { replace([], [t]); continue; }
      if (conflicts.length === 1) {
        const [a] = conflicts;
        if (!single.has(a)) single.set(a,[]);
        single.get(a).push(t);
      } else if (conflicts.length === 2) {
        const a = Math.min(...conflicts), b = Math.max(...conflicts), key = a*edges.length+b;
        if (!dual.has(key)) dual.set(key,[a,b,[]]);
        dual.get(key)[2].push(t);
      }
    }
    const freeExcept = (t,a,b) => edges[t].every(v => owner[v] < 0 || owner[v] === a || owner[v] === b);
    let gains = 0;
    for (const [a,list] of single) {
      if (!chosen.has(a)) continue;
      const good = list.filter(t => freeExcept(t,a,a));
      let found = false;
      for (let i = 0; i < good.length && !found; i++) for (let j = i+1; j < good.length; j++)
        if (disjoint(good[i],good[j])) { replace([a],[good[i],good[j]]); gains++; found=true; break; }
    }
    for (const [a,b,shared] of dual.values()) {
      if (!chosen.has(a) || !chosen.has(b)) continue;
      const candidates = [...(single.get(a)||[]),...(single.get(b)||[]),...shared].filter(t => freeExcept(t,a,b)).slice(0,28);
      let found = false;
      for (let i=0; i<candidates.length && !found; i++) for (let j=i+1; j<candidates.length && !found; j++) {
        if (!disjoint(candidates[i],candidates[j])) continue;
        for (let h=j+1; h<candidates.length; h++)
          if (disjoint(candidates[i],candidates[h]) && disjoint(candidates[j],candidates[h])) {
            replace([a,b],[candidates[i],candidates[j],candidates[h]]);gains++;found=true;break;
          }
      }
    }
    if (!gains && round>2) {
      const idle = [...single.entries()].filter(([a,list]) => chosen.has(a) && list.some(t => freeExcept(t,a,a)));
      shuffle(idle,random);
      for (const [a,list] of idle.slice(0,50)) {
        const t = list.find(t => chosen.has(a) && freeExcept(t,a,a));
        if (t !== undefined) replace([a],[t]);
      }
    }
  }
  return [...chosen];
}
function roundStep(v, iteration) {
  const primes = primeList(v.last_prime);
  const seed = (0x402e23 + iteration*6321 + v.last_prime) | 0;
  const d2 = iteration < 95 ? [.92,.80,.97,.72,.85,.99][iteration%6] : 1;
  const d3 = iteration < 95 ? [.045,.09,.12,.02,.065,.03][iteration%6] : [.88,1,.95,1,.82,1][iteration%6];
  const fractions = iteration < 136 ? [d2,d3] : [1,1,[1,.90,1,.95,1,1][iteration%6]];
  if (iteration >= 160) fractions.splice(0, fractions.length, 1, 1, 1, [1,.9,1,1][iteration%4]);
  const cap = iteration < 168 ? 0 : [8,10,12,7,10,14,9,12][iteration%8];
  const phase = freeRows(v, primes, seed, fractions, cap);
  const graph = pairGraph(phase, primes, v.gap);
  const first = initialMatching(graph, seed ^ 2479991);
  const matched = improve(graph,first,seed ^ 111513);
  const { free, vacant, residues } = phase;
  const sites = new Set(), used = new Set();
  for (const t of matched) {
    const [i,j,w] = graph.edges[t], index = free[w-vacant.length], p = primes[index];
    if (sites.has(i) || sites.has(j) || used.has(index) || (vacant[i]-vacant[j])%p)
      throw Error("invalid disjoint pairs");
    sites.add(i); sites.add(j); used.add(index);
    residues[index] = vacant[i] % p;
  }
  const single = vacant.filter((_,i)=>!sites.has(i)), remaining = free.filter(i=>!used.has(i));
  if (single.length > remaining.length) return {v, improved:false, pairs:matched.length};
  for (let i=0; i<single.length; i++) residues[remaining[i]]=single[i]%primes[remaining[i]];
  const covered = extend(v,primes,residues,-1,v.gap+1);
  const result = refillFlanks(covered,primes,seed);
  inspect(result,primes);
  return {v:result, improved:true, pairs:matched.length, selected:phase.selected, residual:phase.oldVacant};
}
function tryTrim(full, drop, iteration, depth) {
  const all=primeList(full.last_prime);
  const primes=all.slice(0,all.length-drop);
  const old={prime_count:primes.length,last_prime:primes.at(-1),gap:full.gap,
    residues:full.residues.slice(0,primes.length),partial:true};
  const seed=(0xc627a + 54851*iteration + 317*drop + full.last_prime)|0;
  const fractions=depth===1?[0,0]:depth===2?[1,0]:depth===3?[1,1]:
    depth===4?[1,1,1]:[1,1,1,1];
  const phase=freeRows(old,primes,seed,fractions,depth>5?depth:0);
  const graph=pairGraph(phase,primes,old.gap);
  const matched=improve(graph,initialMatching(graph,seed+7643),seed+64362);
  const {free,vacant,residues}=phase,positions=new Set(),used=new Set();
  for(const t of matched){
    const [i,j,d]=graph.edges[t],row=free[d-vacant.length];
    if(positions.has(i)||positions.has(j)||used.has(row)||(vacant[i]-vacant[j])%primes[row])throw Error("invalid trim matching");
    positions.add(i);positions.add(j);used.add(row);residues[row]=vacant[i]%primes[row];
  }
  const remain=free.filter(i=>!used.has(i)),need=vacant.filter((x,i)=>!positions.has(i));
  const deficit=need.length-remain.length;
  const measure={drop,iteration,depth,deficit,selected:phase.selected,oldVacant:phase.oldVacant,pairs:matched.length};
  if(deficit>0)return {measure};
  for(let i=0;i<need.length;i++)residues[remain[i]]=need[i]%primes[remain[i]];
  const candidate=extend(old,primes,residues,-1,old.gap+1);
  delete candidate.partial;
  const v=refillFlanks(candidate,primes,seed+22559);
  return {v,measure,census:inspect(v,primes).census};
}
module.exports = { tryTrim, inspect, primeList };
