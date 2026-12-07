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

function buildCoverCatalogue(labels) {
  const n = labels.length, markedPairs = [[0, 1], [0, 2], [1, 2]];
  const faces = [], codes = new Map(), clauses = [];
  function face(a, b, c) {
    const triple = [a, b, c].sort((x, y) => x - y);
    const key = triple.join(",");
    if (!codes.has(key)) {
      codes.set(key, faces.length);
      if (triple[1] < n) {
        faces.push({kind:0, first:triple[0], second:triple[1], marked:triple[2]-n});
      } else {
        const pair = markedPairs.findIndex(([i, j]) => n+i === triple[1] && n+j === triple[2]);
        faces.push({kind:1, first:triple[0], second:0, marked:pair});
      }
    }
    return codes.get(key);
  }
  for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) for (const [a, b] of markedPairs) {
    const ia = (labels[i] >> a) & 1, ib = (labels[i] >> b) & 1;
    const ja = (labels[j] >> a) & 1, jb = (labels[j] >> b) & 1;
    if (ia === ib || ia === ja || ja === jb) continue;
    clauses.push([face(i, j, n+a), face(i, j, n+b), face(i, n+a, n+b), face(j, n+a, n+b)]);
  }
  if (faces.length > 30) throw Error("face mask overflow");
  const clauseMasks = clauses.map(c => c.reduce((m, f) => m | (1 << f), 0));
  let generated = new Set([0]);
  for (const clause of clauses) {
    const next = new Set();
    for (const mask of generated) {
      if (clause.some(f => mask & (1 << f))) next.add(mask);
      else for (const f of clause) next.add(mask | (1 << f));
    }
    generated = next;
  }
  const catalogue = [];
  for (const mask of generated) {
    const entries = faces.map((_, i) => i).filter(i => mask & (1 << i));
    if (entries.some(i => clauseMasks.every(c => c & (mask ^ (1 << i))))) continue;
    catalogue.push({mask, entries});
  }
  function possible(cost, budget) {
    let forbidden = 0;
    for (let f = 0; f < cost.length; f++) {
      if (cost[f].some(([j, x]) => x > budget[j])) forbidden |= 1 << f;
    }
    for (const {mask, entries} of catalogue) {
      if (mask & forbidden) continue;
      const remaining = budget.slice();
      let affordable = true;
      for (const f of entries) {
        for (const [j, x] of cost[f]) {
          if ((remaining[j] -= x) < 0) { affordable = false; break; }
        }
        if (!affordable) break;
      }
      if (affordable) return true;
    }
    return false;
  }
  return {faces, markedPairs, possible, coverCount:catalogue.length};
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

function certifyMask(labels, active, local, replay, zeroOwner = false, payer = 0, threshold = [6, 5]) {
  const n = labels.length, D = replay === "catalogue" ? 660 : 720;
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
  const constraints = [[full,totalLower,ceilRatio(21*D,10)], ...members.map(m => [m,0,D]),
    ...members.map(m => [full^m,totalLower-D,n*D]), ...activeIds.map(i => [(7^labels[i])<<n,0,D])];
  const other=1-payer;
  if(zeroOwner)constraints.push([members[payer],D,D]);
  else constraints.push([members[other],payer ? floorRatio(16*D,25) : floorRatio(7*D,12),D]);
  const difference = local.markedPairs.map(([a, b]) => (members[a]^members[b]) & active);
  const triples = local.faces.map(f => f.kind === 0 ? [f.first,f.second,n+f.marked] :
    [f.first,n+local.markedPairs[f.marked][0],n+local.markedPairs[f.marked][1]]);
  const pairA = [], pairCode = new Map();
  for (let i=0;i<n;i++) for (let j=i+1;j<n;j++) {
    pairCode.set(i*n+j,pairA.length);
    pairA.push(labels[i]^labels[j]);
  }
  const unseen=[];
  for(let sig=1;sig<=full;sig++)if(!(sig&~active)&&!members.some(m=>(active&~m)===sig))unseen.push(sig);
  const duals=[];
  for(let mask=0;mask<=active;mask++)if(!(mask&~active)){
    const w=ids.map(i=>(mask&(1<<i))?2:0);
    duals.push([w,unseen.map(sig=>Math.max(0,2-sumMask(w,sig)))]);
  }
  const half=ids.map(i=>(active&(1<<i))?1:0);
  duals.push([half,unseen.map(sig=>Math.max(0,2-sumMask(half,sig)))]);
  const unknown=ids.filter(i=>!(active&(1<<i)));
  function missingCaps(low,high,rHi,incoming,hHi,zBHi){
    const cap=ids.map(i=>D-sumMask(low,(7^labels[i])<<n));
    const atot=Math.min(sumMask(high,full),ceilRatio(21*D,10));
    if(atot<=D)return null;
    const bneed=(D+floorRatio(D*D,2*(atot-D)))-sumMask(high,7<<n);
    const eHigh=(i,j)=>sumMask(high,(labels[i]^labels[j])<<n);
    function canReceive(f){
      const out=full^f;
      return (out&(out-1))!==0 && members.every(m=>(out&~m)!==0) && sumMask(high,out)>=D;
    }
    const available=unseen.map(sig=>{
      if(!canReceive(sig))return 0;
      let top=11*Math.max(...low.slice(n))>6*D?ceilRatio(6*D,11):D;
      for(const i of activeIds)if(sig&(1<<i))top=Math.min(top,cap[i]);
      if(top<=0)return 0;
      for(let j=0;j<3;j++){
        const mark=active&~members[j],left=sig&~mark,right=mark&~sig, mass=low[n+j];
        if(!left||!right||!mass)continue;
        let hess=Infinity,largest=0;
        for(const i of activeIds)if(left&(1<<i))for(const k of activeIds)if(right&(1<<k))
          {const bound=ceilRatio(3*eHigh(i,k),8);hess=Math.min(hess,bound);largest=Math.max(largest,bound);}
        if(mass<=hess)continue;
        const base=ceilRatio(3*zBHi,4*mass);
        top=Math.min(top,Math.max(base,hess));
        if(mass>largest){
          const Px=sumMask(low,left),Py=sumMask(low,right),Iv=sumMask(hHi,sig);
          if(4*Px*Py>3*Iv)top=Math.min(top,base);
          for(const i of activeIds){
            const opp=(left&(1<<i))?Py:(right&(1<<i))?Px:0;
            if(opp)top=Math.min(top,Math.max(base,ceilRatio(6*incoming[i],8*opp)));
          }
        }
      }
      return top;
    });
    function upper(predicate){
      const values=unseen.map((g,i)=>predicate(g)?available[i]:0);
      let best=values.reduce((a,b)=>a+b,0);
      for(const [w,need]of duals){
        let t=activeIds.reduce((v,i)=>v+w[i]*cap[i],0);if(t>=2*best)continue;
        let heavy=0;
        for(let i=0;i<need.length;i++){t+=need[i]*Math.min(D/2,values[i]);heavy=Math.max(heavy,need[i]*Math.max(0,values[i]-D/2));}
        best=Math.min(best,ceilRatio(t+heavy,2));
      }
      return best;
    }
    if(upper(()=>true)<bneed)return null;
    const deficits=ids.map(()=>0),mandatory=ids.map(()=>0);
    let hasMaximum=unseen.some((sig,j)=>available[j]>0 && 16*sumMask(high,full^sig)>27*D);
    for(const i of unknown){
      const feasible=upper(sig=>canReceive(sig|(1<<i)));
      if(16*(sumMask(high,(7^labels[i])<<n)+feasible)>27*D)hasMaximum=true;
      deficits[i]=Math.max(0,D-sumMask(high,(7^labels[i])<<n)-feasible);
      if(deficits[i])return null;
    }
    if(!hasMaximum)return null;
    for(const i of activeIds)mandatory[i]=Math.max(0,bneed-upper(sig=>!(sig&(1<<i))));
    return mandatory;
  }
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
      const mandatory=missingCaps(low,high,rHi,incoming,hHi,zBHi);
      if(!mandatory)return close("linear");
      for(const i of activeIds)hHi[i]=Math.min(hHi[i],high[i]*(D-sumMask(low,(7^labels[i])<<n)-mandatory[i]));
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
      low[n+2]=Math.max(low[n+2],floorRatio(5*low[n+payer],3)-high[n+other]);
      low[n]=Math.max(low[n],floorRatio(3*low[n+1],5));
      low[n+1]=Math.max(low[n+1],floorRatio(3*low[n],5));
      high[n]=Math.min(high[n],ceilRatio(5*high[n+1],3));
      high[n+1]=Math.min(high[n+1],ceilRatio(5*high[n],3));
      if (!zeroOwner) {
        const ownerResidual=[Math.max(0,D-low[n]-low[n+2]),Math.max(0,D-low[n+1])];
        high[other]=Math.min(high[other],ceilRatio(3*ownerResidual[payer],4));
        const rbound=ceilRoot(2*high[other]*ownerResidual[other]),need=D-rbound;
        const m=members[other],hu=sumMask(high,m);
        if(hu<need) return close("moments");
        for(const i of ids) if(m&(1<<i)) low[i]=Math.max(low[i],need-hu+high[i]);
      }
      if (low.some((v,i) => v > high[i])) return close("linear");
      const hLo = ids.map(i => Math.max(0,zALo-sumMask(hHi,full^(1<<i))));
      const rALo = hLo.map((v,i) => Math.max(high[i] ? floorRatio(v,high[i]) : 0,
        sumMask(high,full^(1<<i)) < D ? Math.max(0,D-sumMask(high,(7^labels[i])<<n)) : 0));
      if (rALo.some((v,i) => v>0 && !(active & (1<<i)))) return close("moments");
      budget = [...ids.map(i => 6*incoming[i]-3*rALo[i]**2),
        ...marked.map(j => 6*Math.min(sumMask(hHi,full^members[j]),zAHi-sumMask(hLo,members[j]))-3*rLo[j]**2),
        ...difference.map(m => 3*sumMask(high,m)),
        D**3-3*dBLo-3*ids.reduce((s,i) => s+low[i]*rALo[i]**2,0),
        ...pairA.map(m => 3*sumMask(high,m<<n))];
      if (budget.some(v => v < 0)) return close("moments");
      if (previous === low.join(",") + "/" + high.join(",")) break;
    }
    const costs = triples.map(([a,b,c],f) => {
      const items = [[a,8*low[b]*low[c]],[b,8*low[a]*low[c]],
                     [c,8*low[a]*low[b]],[n+6,8*low[a]*low[b]*low[c]]];
      const face = local.faces[f];
      if (!face.kind) items.push([n+7+pairCode.get(face.first*n+face.second),8*low[n+face.marked]]);
      if (face.kind) items.push([n+3+face.marked,8*low[a]]);
      return items;
    });
    if (!local.possible(costs,budget)) return close("local");
    let split = -1, longest = -1;
    for (const i of coordinates) {
      const width = high[i]-low[i];
      if (width <= 2) continue;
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
  const lower=coordinates.map(()=>0),upper=coordinates.map(()=>D);
  lower[n]=floorRatio(D,2);
  lower[n+1]=floorRatio(D,2); upper[n+2]=floorRatio(D,2);
  if(zeroOwner)upper[payer]=0;
  else upper[other]=ceilRatio(3*D,8);
  visit(lower,upper,0);
  const leafCount = Object.values(stats.exclusions).reduce((s,v)=>s+v,0);
  if (2*leafCount !== stats.nodes+1) throw Error("incomplete subdivision");
  return {labels,activeMask:active,...stats};
}


const option=process.argv[2];
if(option&&!["branch","catalogue"].includes(option))throw Error("expected branch or catalogue");
const receipt={};
for(const mode of option?[option]:["branch","catalogue"]){
  const make=mode==="branch"?buildSquareBranches:buildCoverCatalogue;
  receipt[mode]=[];
  for(const payer of [0,1])for(const zero of [false,true])for(const add of [false,true]){
    const labels=add?[2,5,3,7,4]:[2,5,3,7];
    receipt[mode].push({payer,zero,add,...certifyMask(labels,15,make(labels),mode,zero,payer,[7,6])});
  }
}
console.log(JSON.stringify(receipt,null,2));
