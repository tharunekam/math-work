function buildSquareBranches(labels) {
  const markedPairs = [[0, 1], [0, 2], [1, 2]];
  const faces = [];
  const faceIndex = new Map();
  const clauses = [];
  function face(kind, first, second, marked) {
    const name = [kind, first, second, marked].join(",");
    if (!faceIndex.has(name)) {
      faceIndex.set(name, faces.length);
      faces.push({kind, first, second, marked});
    }
    return faceIndex.get(name);
  }
  for (let pair = 0; pair < markedPairs.length; pair++) {
    const [a, b] = markedPairs[pair];
    const left = [], right = [];
    labels.forEach((signature, i) => {
      const ab = (signature >> a) & 1, bb = (signature >> b) & 1;
      if (ab && !bb) left.push(i);
      if (bb && !ab) right.push(i);
    });
    for (const i of left) for (const j of right) {
      const low = Math.min(i, j), high = Math.max(i, j);
      clauses.push([face(0, low, high, a), face(0, low, high, b),
                    face(1, i, 0, pair), face(1, j, 0, pair)]);
    }
  }
  const incident = faces.map((_, f) => clauses.flatMap((c, i) => c.includes(f) ? [i] : []));
  function possible(cost, budget) {
    const selected = clauses.map(() => 0);
    function visit() {
      let shortest = null;
      for (let i = 0; i < clauses.length; i++) {
        if (selected[i]) continue;
        const options = clauses[i].filter(f => cost[f].every(([j, x]) => x <= budget[j]));
        if (!options.length) return false;
        if (shortest === null || options.length < shortest.length) shortest = options;
      }
      if (shortest === null) return true;
      for (const f of shortest) {
        for (const [j, x] of cost[f]) budget[j] -= x;
        for (const i of incident[f]) selected[i]++;
        if (visit()) return true;
        for (const i of incident[f]) selected[i]--;
        for (const [j, x] of cost[f]) budget[j] += x;
      }
      return false;
    }
    return visit();
  }
  return {faces, markedPairs, possible};
}

function sumMask(values, mask) {
  let total = 0;
  for (let i = 0; mask; mask >>= 1, i++) if (mask & 1) total += values[i];
  return total;
}

function floorRatio(x, y) {
  const result = Math.floor(x/y);
  if (!Number.isSafeInteger(x) || !Number.isSafeInteger(y) || !(result*y <= x && x < (result+1)*y)) {
    throw Error("outward integer division failed");
  }
  return result;
}
const ceilRatio = (x, y) => -floorRatio(-x, y);

function ceilRoot(x) {
  const result = Math.ceil(Math.sqrt(x));
  if (!Number.isSafeInteger(x) || result*result < x || (result > 0 && (result-1)**2 >= x)) {
    throw Error("square root enclosure failed");
  }
  return result;
}

function certifyMask(labels, active, local, replay, threshold = [13, 6]) {
  const n = labels.length, special=labels.join(",")==="1,2,4,3,5,7" && (active===31 || active===63);
  const D=240;
  const ids = labels.map((_, i) => i), coordinates = Array.from({length:n+3}, (_, i) => i);
  const marked = [0, 1, 2], full = (1 << n) - 1, activeIds = ids.filter(i => active & (1 << i));
  const members = marked.map(j => ids.reduce((m, i) => m | (((labels[i] >> j) & 1) << i), 0));
  const totalLower = D*threshold[0]/threshold[1];
  if (!Number.isInteger(totalLower) || D%6) throw Error("nonintegral threshold grid");
  const forced = [];
  for (const i of ids) for (const j of ids) {
    if (i < j && !(labels[i] & labels[j]) && labels.includes(labels[i] | labels[j])) forced.push([i, j]);
  }
  const pack = Array.from({length:9}, (_, m) => m < 8 ?
      [2*(m&1), 2*((m>>1)&1), 2*((m>>2)&1)] : [1, 1, 1])
    .filter(w => activeIds.every(i => w.reduce((s, v, j) => s + ((labels[i] & (1<<j)) ? 0 : v), 0) <= 2));
  const constraints = [[full, totalLower, 3*D], ...members.map(m => [m,0,D]),
    ...members.map(m => [full^m,totalLower-D,n*D]), ...activeIds.map(i => [(7^labels[i])<<n,0,D])];
  const difference = local.markedPairs.map(([a, b]) => (members[a]^members[b]) & active);
  const triples = local.faces.map(f => f.kind === 0 ? [f.first,f.second,n+f.marked] :
    [f.first,n+local.markedPairs[f.marked][0],n+local.markedPairs[f.marked][1]]);
  const kz=activeIds.length,sep=ids.flatMap(i=>ids.filter(j=>j>i).map(j=>[i,j])),known=marked.map(k=>activeIds.reduce((m,i,t)=>m|((labels[i]&(1<<k))?0:1<<t),0));
  if(kz<5||kz>6)throw Error('requires five or six marks');
  const stats = {nodes:0, depth:0, exclusions:{linear:0, moments:0, pair:0, local:0}};
  function close(reason) { stats.exclusions[reason]++; }
  function visit(low, high, depth) {
    stats.nodes++;
    stats.depth = Math.max(stats.depth, depth);
    let budget;
    for (let round = 0; round < (replay === "catalogue" ? 5 : 7); round++) {
      const previous = low.join(",") + "/" + high.join(",");
      for (const [mask, lower, upper] of constraints) {
        const lo = sumMask(low,mask), hi = sumMask(high,mask);
        if (lo > upper || hi < lower || (mask === full && hi === lower)) return close("linear");
        for (const i of coordinates) if (mask & (1<<i)) {
          const oldLow = low[i], oldHigh = high[i];
          low[i] = Math.max(oldLow, lower-hi+oldHigh);
          high[i] = Math.min(oldHigh, upper-lo+oldLow);
        }
      }
      const rLo = members.map(m => Math.max(0,D-sumMask(high,m)));
      const rHi = members.map(m => Math.min(D,D-sumMask(low,m)));
      if (rHi.some(v => v < 0)) return close("linear");
      const phi = rHi.map((u,j) => {
        const t = Math.max(rLo[j],Math.min(u,2*D/3));
        return 4*D*t-3*t*t;
      });
      const zBLo = rLo.reduce((s,r,j) => s+low[n+j]*r, 0);
      const zBHi = Math.min(D*D/3,
        rHi.reduce((s,r,j) => s+high[n+j]*r,0),
        Math.max(...pack.map(w => ceilRatio(w.reduce((s,v,j) => s+v*rHi[j]*D,0),2))));
      const dBLo = rLo.reduce((s,r,j) => s+low[n+j]*r*r,0);
      const incoming = labels.map(sig =>
        Math.min(zBHi, rHi.reduce((s,r,j) => s+((sig & (1<<j)) ? high[n+j]*r : 0),0)));
      const hHi = labels.map((sig,i) => active & (1<<i) ?
        high[i]*Math.min(D-sumMask(low,(7^sig)<<n),ceilRoot(2*incoming[i])) : 0);
      const zALo = Math.max(0,floorRatio(zBLo,2),...forced.map(([i,j]) => floorRatio(4*low[i]*low[j],3)));
      const zAHi = Math.min(D*D/3, D*D/2-zBLo, ceilRatio(2*D**3-3*dBLo,6*D),
        ceilRatio(phi.reduce((s,v,j) => s+high[n+j]*v,0),2*D),
        ceilRatio(Math.max(...pack.map(w => w.reduce((s,v,j) => s+v*D*phi[j],0))),4*D),
        sumMask(hHi,active));
      if (zALo > zAHi || zBLo > zBHi || zALo+zBLo >= D*D/2 || hHi.some(v => v < 0)) {
        return close("moments");
      }
      for (const [i,j] of forced) {
        if (4*low[i]*low[j] > 3*zAHi) return close("pair");
        if (low[i]) high[j] = Math.min(high[j],ceilRatio(3*zAHi,4*low[i]));
        if (low[j]) high[i] = Math.min(high[i],ceilRatio(3*zAHi,4*low[j]));
      }
      if (low.some((v,i) => v > high[i])) return close("linear");
      const hLo = ids.map(i => Math.max(0,zALo-sumMask(hHi,full^(1<<i))));
      const rALo = hLo.map((v,i) => high[i] ? floorRatio(v,high[i]) : 0);
      const dALo=ids.reduce((sum,i)=>sum+low[i]*rALo[i]*rALo[i],0);
      const missingSyms=activeIds.map((i,t)=>known.includes(1<<t)?0:Math.max(0,D-rALo[i]-sumMask(low,(7^labels[i])<<n)));
      const extra=low.slice(n).some(v=>2*v>D)?0:Math.max(0,...missingSyms.map(u=>u-D/2));
      const pot=known.reduce((z,mask,j)=>{const h=2-Array.from({length:kz},(_,i)=>((mask>>i)&1)).reduce((a,b)=>a+b,0);return z+h*(h>0?high[n+j]:low[n+j]);},0)
        +activeIds.reduce((z,i)=>z+D-rALo[i],0)+missingSyms.reduce((z,u)=>z+Math.min(u,D/2),0)+extra;
      if(2*pot<=13*D) return close("linear");
      if(2*sumMask(low,7<<n)>3*D){
        const sigs=activeIds.map(i=>labels[i]); if(kz===6||![3,5,6,7].every(v=>sigs.includes(v)))return close("linear");
        const slot=[1,2,4].findIndex(v=>sigs.includes(v));if(slot<0)return close("linear");
        low[n+slot]=Math.max(low[n+slot],D/2);
        for(const j of marked)if(j!==slot)high[n+j]=Math.min(high[n+j],D/2);
      }
      budget = [...ids.map(i => 6*incoming[i]-3*rALo[i]**2),
        ...marked.map(j => 6*Math.min(sumMask(hHi,full^members[j]),zAHi-sumMask(hLo,members[j]))-3*rLo[j]**2),
        ...difference.map(m => 3*sumMask(high,m)),
        D**3-3*dBLo-3*dALo, (4*zBHi-2*zALo)*D-3*dBLo, (4*zAHi-2*zBLo)*D-3*dALo,
        ...sep.map(([i,j])=>3*sumMask(high,(labels[i]^labels[j])<<n))];
      if (budget.some(v => v < 0)) return close("moments");
      if (previous === low.join(",") + "/" + high.join(",")) break;
    }
    const costs = triples.map(([a,b,c],f) => {
      const items = [[a,8*low[b]*low[c]],[b,8*low[a]*low[c]],
                     [c,8*low[a]*low[b]],[n+6,8*low[a]*low[b]*low[c]]];
      const face = local.faces[f];
      items.push([n+7+face.kind,8*low[a]*low[b]*low[c]]);
      if(face.kind) items.push([n+3+face.marked,8*low[a]]);else items.push([n+9+sep.findIndex(([i,j])=>i===face.first&&j===face.second),8*low[c]]);
      return items;
    });
    if (!local.possible(costs,budget)) return close("local");
    let split = -1, longest = -1;
    for (const i of coordinates) {
      const width = high[i]-low[i];
      if (width <= 1) continue;
      const score = width*(i<n ? (replay==="catalogue" ? 3 : 4) : 2);
      if (score>longest || (replay==="catalogue" && score===longest)) {
        longest=score;
        split=i;
      }
    }
    if (split<0) throw Error("unresolved real box "+JSON.stringify({labels,active,low,high}));
    const middle=floorRatio(low[split]+high[split],2), left=high.slice(), right=low.slice();
    left[split]=middle; right[split]=middle;
    if (replay==="catalogue") {
      visit(right,high.slice(),depth+1);
      visit(low.slice(),left,depth+1);
    } else {
      visit(low.slice(),left,depth+1);
      visit(right,high.slice(),depth+1);
    }
  }
  visit([...labels.map(t => [1,2,4].includes(t) ? Math.max(0,totalLower-2*D) : 0),0,0,0],
        coordinates.map(() => D),0);
  const leafCount = Object.values(stats.exclusions).reduce((s,v)=>s+v,0);
  if (2*leafCount !== stats.nodes+1) throw Error("incomplete subdivision");
  return {labels,activeMask:active,...stats};
}



function cases(){const res=[],seen=new Set(),all=[1,2,4,3,5,6,7],perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,1,0],[2,0,1]];
for(const missing of [-1,3,5,6,7]){
const L=all.filter(x=>x!==missing);
for(let m=0;m<(1<<L.length);m++){const M=L.filter((v,i)=>m>>i&1);if(M.length!==5)continue;const ids=perm.map(p=>{const sig=x=>p.reduce((a,v,i)=>a+((x>>i&1)<<v),0);return [L,M].map(a=>a.map(sig).sort().join("")).join(":")}).sort();if(seen.has(ids[0]))continue;seen.add(ids[0]);res.push([L,m]);}}
return res;}
const catalogue=cases();
if(catalogue.length!==12)throw Error("five-mark orbit count");
const rows=catalogue.map(([labels,mask])=>certifyMask(labels,mask,buildSquareBranches(labels),"audit",[41,20]));
console.log(JSON.stringify(rows,null,2));
