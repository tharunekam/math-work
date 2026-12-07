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
  const groups = markedPairs.map((_,k)=>clauses.filter(c=>faces[c[2]].marked===k));
  const groupCovers = groups.map(group=>{
    const keys=[...new Set(group.flat())], index=new Map(keys.map((f,k)=>[f,k]));
    if(keys.length>29)throw Error("group face mask overflow");
    const masks=group.map(c=>c.reduce((s,f)=>s|(1<<index.get(f)),0));
    let old=[0];
    for(const clause of masks){
      const next=new Set();
      for(const used of old) {
        if(used&clause)next.add(used);
        else for(let rest=clause;rest;rest&=rest-1)next.add(used|(rest&-rest));
      }
      old=[...next];
    }
    return old.filter(mask=>{
      for(let used=mask;used;used&=used-1){
        const sub=mask^(used&-used);
        if(masks.every(c=>c&sub))return false;
      }
      return true;
    }).map(mask=>keys.filter((_,j)=>mask&(1<<j)));
  });
  function possible(cost,budget){
    const eligible=cost.map(items=>items.every(([j,x])=>x<=budget[j]));
    const lists=groupCovers.map(family=>family.filter(c=>c.every(f=>eligible[f])));
    if(lists.some(family=>!family.length))return false;
    lists.sort((a,b)=>a.length-b.length);
    const selected=faces.map(()=>false);
    function visit(k){
      if(k===lists.length)return true;
      for(const cover of lists[k]){
        const fresh=cover.filter(f=>!selected[f]);
        let ok=true;
        for(const f of fresh){
          selected[f]=true;
          for(const [j,x]of cost[f]){budget[j]-=x;if(budget[j]<0)ok=false;}
        }
        if(ok&&visit(k+1))return true;
        for(const f of fresh){selected[f]=false;for(const [j,x]of cost[f])budget[j]+=x;}
      }
      return false;
    }
    return visit(0);
  }
  return {faces,markedPairs,possible,counts:groupCovers.map(a=>a.length)};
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

function fourthMarkModels(labels, active, D) {
  const n=labels.length, ids=labels.map((_,i)=>i), extra=ids.filter(i=>!(active&(1<<i)));
  const ownerU=labels.indexOf(3), out=[];
  for(let select=0;select<1<<extra.length;select++) {
    const ubits=ids.reduce((m,i)=>m|((active&(1<<i))&&i!==ownerU?1<<i:0),0) |
      extra.reduce((m,i,k)=>m|(select&(1<<k)?1<<i:0),0);
    const z=labels.map((x,i)=>x|(ubits&(1<<i)?8:0)), faces=[],id=new Map(),clauses=[],pairB=[];
    function face(a,b,c,pair) {
      const v=[a,b,c].sort((i,j)=>i-j),key=v.join(',');
      if(!id.has(key)){id.set(key,faces.length);faces.push({v,pair});}
      return id.get(key);
    }
    for(let x=0;x<4;x++)for(let y=x+1;y<4;y++) {
      const hit=ids.reduce((m,i)=>m|(((((z[i]>>x)^(z[i]>>y))&1) && (active&(1<<i)))?1<<i:0),0);
      const code=pairB.length;pairB.push(hit);
      for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
        const av=((z[a]>>x)&1)-((z[a]>>y)&1),bv=((z[b]>>x)&1)-((z[b]>>y)&1);
        if(!av||av!==-bv)continue;
        const pairA=n+11+(a*(2*n-a-1))/2+b-a-1, pairOpp=n+4+code;
        clauses.push([face(a,b,n+x,pairA),face(a,b,n+y,pairA),face(a,n+x,n+y,pairOpp),face(b,n+x,n+y,pairOpp)]);
      }
    }
    const incidence=faces.map((_,i)=>clauses.flatMap((c,k)=>c.includes(i)?[k]:[]));
    const perfect2=ids.map(i=>!!((ubits>>i)&1)===!!(labels[i]&1));
    const incompatible=ids.filter(i=>!perfect2[i]);
    const strictDominated=[0,1,2].some(j=>ids.every(i=>!(ubits&(1<<i))||!!(labels[i]&(1<<j))));
    if(strictDominated)continue;
    out.push({ubits,faces,clauses,pairB,incidence,incompatible});
  }
  return out;
}

function fourthMarkCover(models, low, high, budget, uBudget, D, mode, payer, ownerS, ownerU) {
  const n=low.length-3;
  for(const {ubits,faces,clauses,pairB,incidence,incompatible} of models) {
    if(sumMask(high,ubits)<D || incompatible.some(i=>2*low[i]>D))continue;
    const local=[...budget.slice(0,n+3),uBudget,...pairB.map(m=>3*sumMask(high,m)),budget[n+6],...budget.slice(n+7)];
    const p=[...low,D/2], costs=faces.map(({v:[a,b,c],pair})=>{
      const middle=pair<n+10?a:c;
      return [[a,8*p[b]*p[c]],[b,8*p[a]*p[c]],[c,8*p[a]*p[b]],[n+10,8*p[a]*p[b]*p[c]],[pair,8*p[middle]]];
    });
    const selected=clauses.map(()=>0);
    const markedFace=[ownerS,ownerU,n+(payer===0?0:3)].sort((a,b)=>a-b);
    const forced=faces.findIndex(({v})=>v.every((x,i)=>x===markedFace[i]));
    if(forced<0)throw Error("missing compulsory owner face");
    if(costs[forced].some(([j,x])=>x>local[j]))continue;
    for(const [j,x] of costs[forced])local[j]-=x;
    for(const k of incidence[forced])selected[k]++;
    function possible() {
      let shortest=null;
      const seq=mode==="catalogue"?clauses.length-1:0,dir=mode==="catalogue"?-1:1;
      for(let k=seq;k>=0&&k<clauses.length;k+=dir){
        if(selected[k])continue;
        const cand=clauses[k].filter(i=>costs[i].every(([j,x])=>x<=local[j]));
        if(!cand.length)return false;
        if(!shortest||cand.length<shortest.length)shortest=cand;
      }
      if(!shortest)return true;
      if(mode==="catalogue")shortest.reverse();
      for(const i of shortest){
        for(const [k,x] of costs[i])local[k]-=x;
        for(const k of incidence[i])selected[k]++;
        if(possible())return true;
        for(const k of incidence[i])selected[k]--;
        for(const [k,x] of costs[i])local[k]+=x;
      }
      return false;
    }
    if(possible())return true;
  }
  return false;
}
function certifyMask(labels, active, local, replay, payer) {
  const n = labels.length, D = replay === "catalogue" ? 660 : 720;
  const ids = labels.map((_, i) => i), coordinates = Array.from({length:n+3}, (_, i) => i);
  const marked = [0, 1, 2], full = (1 << n) - 1, activeIds = ids.filter(i => active & (1 << i));
  const members = marked.map(j => ids.reduce((m, i) => m | (((labels[i] >> j) & 1) << i), 0));
  const totalLower = D + floorRatio(D,2*(activeIds.length-1));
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
  const ownerS=labels.indexOf(4),ownerU=labels.indexOf(3),singletonU=1<<ownerU;
  const fourModels=fourthMarkModels(labels,active,D);
  if(ownerS<0||ownerU<0||!(active&(1<<ownerS))||!(active&singletonU))throw Error("owner signature");
  constraints.push([7<<n,floorRatio(4*D,3),3*D]);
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
    const bneed=Math.max(floorRatio(11*D,5),D+floorRatio(D*D,2*(atot-D)))-sumMask(high,7<<n);
    const eHigh=(i,j)=>sumMask(high,(labels[i]^labels[j])<<n);
    function canReceive(f){
      const out=full^f;
      return (out&(out-1))!==0 && members.every(m=>(out&~m)!==0) && sumMask(high,out)>=D;
    }
    if(!unseen.includes(singletonU))return null;
    const available=unseen.map(sig=>{
      if(!canReceive(sig))return 0;
      let top=sig===singletonU?ceilRatio(2*D,3):ceilRatio(D,2);
      if(11*low[n]>6*D)top=Math.min(top,ceilRatio(6*D,11));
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
    if(available[unseen.indexOf(singletonU)]<D/2)return null;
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
    mandatory[ownerU]=Math.max(mandatory[ownerU],D/2);
    return mandatory;
  }
  const stats = {nodes:0, depth:0, exclusions:{linear:0, moments:0, pair:0, local:0}};
  function close(reason) { stats.exclusions[reason]++; }
  function visit(low, high, depth) {
    stats.nodes++;
    stats.depth = Math.max(stats.depth, depth);
    let budget,uBudget=0;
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
      const uMin=D/2, pMin=payer===0?low[n]:uMin;
      const capS=Math.max(0,D-low[n]-low[n+1]),capU=Math.max(0,D-uMin-low[n+2]);
      if(8*pMin>3*sumMask(high,7<<n))return close("pair");
      low[n+2]=Math.max(low[n+2],floorRatio(8*pMin,3)-high[n]-high[n+1]);
      if(payer===0){
        high[n]=Math.min(high[n],ceilRatio(3*(high[n+1]+high[n+2]),5));
        high[ownerU]=Math.min(high[ownerU],ceilRatio(3*capS,4));
      }else{
        high[ownerS]=Math.min(high[ownerS],ceilRatio(3*capU,4));
      }
      high[ownerU]=Math.min(high[ownerU],ceilRatio(3*incoming[ownerS],4*pMin));
      high[ownerS]=Math.min(high[ownerS],ceilRatio(3*incoming[ownerU],4*pMin));
      const rsU=ceilRoot(2*hHi[ownerS]);
      const possU=sumMask(high,members[0]),minU=D-rsU;
      if(possU<minU)return close("moments");
      for(const i of ids)if(members[0]&(1<<i))low[i]=Math.max(low[i],minU-possU+high[i]);
      if (low.some((v,i) => v > high[i])) return close("linear");
      const hLo = ids.map(i => Math.max(0,zALo-sumMask(hHi,full^(1<<i))));
      const rALo = hLo.map((v,i) => Math.max(high[i] ? floorRatio(v,high[i]) : 0,
        sumMask(high,full^(1<<i)) < D ? Math.max(0,D-sumMask(high,(7^labels[i])<<n)) : 0));
      if (rALo.some((v,i) => v>0 && !(active & (1<<i)))) return close("moments");
      uBudget=6*hHi[ownerU];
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
    if (!local.possible(costs,budget.slice()) || !fourthMarkCover(fourModels,low,high,budget,uBudget,D,replay,payer,ownerS,ownerU)) return close("local");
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
  lower[n]=D/2;upper[n]=ceilRatio(5*D,6);upper[n+1]=D/2;upper[n+2]=D/2;lower[n+2]=floorRatio(D,3);
  visit(lower,upper,0);
  const leafCount = Object.values(stats.exclusions).reduce((s,v)=>s+v,0);
  if (2*leafCount !== stats.nodes+1) throw Error("incomplete subdivision");
  return {labels,activeMask:active,...stats};
}


function ownersCases(){const o=[];const has=(m,i)=>!!(m&(1<<(i-1)));for(let a=0;a<128;a++){if(!(has(a,4)&&has(a,3))||[1,2,3,4,5,6,7].filter(i=>has(a,i)).length<4||has(a,2)||has(a,6))continue;for(let m=a;m<128;m++){if((a&m)!==a)continue;const labels=[1,2,3,4,5,6,7].filter(i=>has(m,i)),active=labels.reduce((v,t,i)=>v+(has(a,t)?1<<i:0),0);for(const payer of [0,1])o.push({labels,active,marks:a,model:m,payer});}}return o;}
const mode=process.argv[2];
if(mode&&!["branch","catalogue"].includes(mode))throw Error("expected branch or catalogue");
const models=ownersCases().filter(c=>c.labels.length-c.active.toString(2).replaceAll("0","").length>=2)
 .sort((a,b)=>a.model-b.model||a.marks-b.marks||a.payer-b.payer);
if(models.length!==26)throw Error("incorrect model roster");
const receipt={};
for(const kind of mode?[mode]:["branch","catalogue"]){const make=kind==="branch"?buildSquareBranches:buildCoverCatalogue;
 receipt[kind]=models.map(c=>({...c,...certifyMask(c.labels,c.active,make(c.labels),kind,c.payer)}));}
console.log(JSON.stringify(receipt,null,2));
