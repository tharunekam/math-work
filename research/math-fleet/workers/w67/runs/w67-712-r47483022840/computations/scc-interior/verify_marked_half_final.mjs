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

function certifyMask(labels, active, local, replay, zeroOwner = false, mode = "full") {
  const n = labels.length, D = replay === "catalogue" ? 660 : 720;
  const ids = labels.map((_, i) => i), coordinates = Array.from({length:n+3}, (_, i) => i);
  const marked = [0, 1, 2], full = (1 << n) - 1, activeIds = ids.filter(i => active & (1 << i));
  const members = marked.map(j => ids.reduce((m, i) => m | (((labels[i] >> j) & 1) << i), 0));
  const totalLower = D+floorRatio(22*D,33*activeIds.length-32);
  if (!Number.isInteger(totalLower) || D%6) throw Error("nonintegral threshold grid");
  const X=ids.reduce((m,i)=>m|((labels[i]&3)===2?1<<i:0),0);
  const Y=ids.reduce((m,i)=>m|((labels[i]&3)===1?1<<i:0),0);
  const forced = [];
  for (const i of ids) for (const j of ids) {
    if (i < j && !(labels[i] & labels[j]) && labels.includes(labels[i] | labels[j])) forced.push([i, j]);
  }
  const pack = Array.from({length:9}, (_, m) => m < 8 ?
      [2*(m&1), 2*((m>>1)&1), 2*((m>>2)&1)] : [1, 1, 1])
    .filter(w => activeIds.every(i => w.reduce((s, v, j) => s + ((labels[i] & (1<<j)) ? 0 : v), 0) <= 2));
  const constraints = [[full, totalLower, ceilRatio(3*D,2)], ...members.map(m => [m,0,D]),
    ...members.map(m => [full^m,totalLower-D,n*D]), ...activeIds.map(i => [(7^labels[i])<<n,0,D])];
  if (zeroOwner) constraints.push([X,0,0],[members[0],D,D]);
  else constraints.push([members[1],floorRatio(16*D,25),D],[Y,0,ceilRatio(3*D,8)]);
  const i4=labels.indexOf(4),has1=labels.includes(1),has2=labels.includes(2);
  const oneMarked=labels.includes(1)&&(active&(1<<labels.indexOf(1)));
  const outsideW=i4<0?full:full^(1<<i4);
  if(!zeroOwner&&has1){
    if(i4<0)constraints.push([0,1,0]);
    else constraints.push([outsideW,0,D],[1<<i4,totalLower-D,ceilRatio(D,2)]);
  }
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
    const fifthIsUnmarked=[1,5].some(t=>labels.includes(t)&&!(active&(1<<labels.indexOf(t))));
    const globalA=ceilRatio(3*D,2);
    const atot=Math.min(sumMask(high,full),globalA);
    if(atot<=D)return null;
    const bneed=Math.max(floorRatio(11*D,5),D+floorRatio(D*D,2*(atot-D)))-sumMask(high,7<<n);
    const eHigh=(i,j)=>sumMask(high,(labels[i]^labels[j])<<n);
    function canReceive(f){
      const markedF=f&active;
      if(i4>=0&&(f&(1<<i4))){
        if(!zeroOwner&&has1)return false;
        const ryLo=Math.max(0,D-sumMask(high,members[1]));
        if(sumMask(low,markedF)+ryLo>sumMask(high,Y))return false;
        if(has2 && 2*sumMask(low,markedF)>rHi[1])return false;
      }
      const out=full^f;
      return (out&(out-1))!==0 && members.every(m=>(out&~m)!==0) && sumMask(high,out)>=D;
    }
    const available=unseen.map(sig=>{
      if(!canReceive(sig))return 0;
      if(i4>=0 && !canReceive(sig|(1<<i4)) && 4*low[i4]*low[n]>D*D) {
        let gap=0, allStrict=true;
        for(const i of activeIds)if(sig&(1<<i)){
          const b=(labels[i]&2)?n+1:n, charge=4*Math.min(low[i4],low[b]);
          const res=Math.min(D-sumMask(low,(7^labels[i])<<n),ceilRoot(2*incoming[i]));
          const diff=charge-3*res;gap+=diff*(diff>=0?low[i]:high[i]);if(diff<=0)allStrict=false;
        }
        if(gap>0 || allStrict)return 0;
      }
      let top=D/2;
      for(const i of activeIds)if(sig&(1<<i))top=Math.min(top,cap[i]);
      if(top<=0)return 0;
      for(let j=0;j<3;j++){
        const mark=active&~members[j],left=sig&~mark,right=mark&~sig, mass=low[n+j];
        if(!left||!right||!mass)continue;
        let hess=Infinity;
        for(const i of activeIds)if(left&(1<<i))for(const k of activeIds)if(right&(1<<k))
          hess=Math.min(hess,ceilRatio(3*eHigh(i,k),8));
        if(mass<=hess)continue;
        const base=ceilRatio(3*zBHi,4*mass);
        top=Math.min(top,Math.max(base,hess));
        if(j===1){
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
        t+=need.reduce((v,x,i)=>v+x*values[i],0);best=Math.min(best,ceilRatio(t,2));
      }
      return best;
    }
    if(upper(()=>true)<bneed)return null;
    const deficits=ids.map(()=>0),mandatory=ids.map(()=>0);
    const maximumB=false;
    const maximumIndices=[];
    const hrCaps=activeIds.map(i=>Math.min(cap[i],ceilRoot(2*incoming[i])));
    const hiddenMoment=activeIds.reduce((v,i,j)=>{
      const ru=Math.max(0,Math.min(2*hrCaps[j],cap[i]));
      return v+high[i]*ru*(2*cap[i]-ru);
    },0);
    for(const i of unknown){
      const eligible=sig=>canReceive(sig|(1<<i));
      const b=(labels[i]&2)?n+1:n, q=(i4>=0&&i!==i4)?Math.min(low[i4],low[b]):0;
      const priced=sig=>q && !canReceive(sig|(1<<i)|(1<<i4)) &&
        4*low[i4]*low[b]>3*Math.max(incoming[i],sumMask(hHi,sig));
      let feasible=upper(eligible);
      if(q)feasible=Math.min(feasible,upper(sig=>eligible(sig)&&!priced(sig))+ceilRatio(6*incoming[i],8*q));
      if(has1&&!zeroOwner&&i4>=0&&i!==i4&&high[i4]<=low[b]&&low[i4]*low[b]>0&&
         4*low[i4]*low[b]>3*incoming[i]){
        const fanUpper=ceilRatio(3*(4*high[b]*incoming[i]+hiddenMoment),16*low[i4]*low[b]);
        feasible=Math.min(feasible,fanUpper);
      }
      let total=sumMask(high,(7^labels[i])<<n)+feasible;
      if(i4>=0 && low[i4] && (labels[i]&2)) {
        const old=(labels[i]&3)===2?8*low[n]*sumMask(low,Y):0;
        const atY=6*sumMask(hHi,active&~members[1])-3*Math.max(0,D-sumMask(high,members[1]))**2;
        // All targets except x point to w; y cannot be an AAB middle.
        const known=(labels[i]&1)?0:high[n];
        total=Math.min(total,known+ceilRatio(6*incoming[i]+atY-old,8*low[i4]));
      }
      if(total<D)return null;
      if(i!==i4&&labels[i]!==1&&labels[i]!==2&&16*total>27*D){
        if((labels[i]&2)&&4*low[i4]*low[n+1]>D*D)continue;
        if(labels[i]===5){
          // At a label-5 maximum the selected {w,x,v} costs wx at v, wv at x, and xv at w.
          const gW=6*incoming[i4],gV=6*incoming[i],gX=6*sumMask(hHi,X&active)-3*Math.max(0,D-sumMask(high,members[0]))**2;
          const xlo=low[n],xx=sumMask(low,X),yy=sumMask(low,Y);
          if(8*xlo*(low[i4]+xx)>gV||8*(xx*yy+low[i4]*low[i])>gX||8*xlo*low[i]>gW)continue;
        }
        maximumIndices.push(i);
      }
    }
    if(!maximumB&&!maximumIndices.length)return null;
    for(const i of activeIds){
      mandatory[i]=Math.max(0,bneed-upper(sig=>!(sig&(1<<i))));
      if(!maximumB){
        const extra=Math.min(...maximumIndices.map(v=>floorRatio(27*D,16)-
          sumMask(high,(7^labels[v])<<n)-upper(sig=>!(sig&(1<<i))&&canReceive(sig|(1<<v)))));
        mandatory[i]=Math.max(mandatory[i],extra);
      }
    }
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
      if(!mandatory) return close("linear");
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
      low[n+1]=Math.max(low[n+1],floorRatio(5*low[n],3));
      high[n]=Math.min(high[n],ceilRatio(3*high[n+1],5));
      const boundSum=(mask,cap)=>{
        const used=sumMask(low,mask);
        if(used>cap)return false;
        for(const i of ids)if(mask&(1<<i))high[i]=Math.min(high[i],cap-used+low[i]);
        return true;
      };
      if(!zeroOwner && !boundSum(Y,ceilRatio(3*(D-low[n]),4)))return close("moments");
      if(!zeroOwner&&has1){
        const maxW=ceilRatio(D*D,4*low[n]);if(!boundSum(1<<i4,maxW))return close("moments");
        const tilt=(oneMarked && labels.includes(5) && !(active&(1<<labels.indexOf(5))))?low[n+2]:0;
        const hiR=2*(D-low[n+1]-tilt);
        if(hiR<0)return close("moments");
        if(!boundSum(outsideW,D-floorRatio(rLo[0],4))||!boundSum(members[1],
          D-sumMask(low,Y)-floorRatio(rLo[0],4)))return close("moments");
        for(const m of [members[0],members[1]]){
          const hi=sumMask(high,m),need=D-hiR;
          if(hi<need)return close("moments");
          for(const i of ids)if(m&(1<<i))low[i]=Math.max(low[i],need-hi+high[i]);
        }
      }else if(!zeroOwner&&has2){
        if(!boundSum(outsideW,D+ceilRatio(rHi[1],2)))return close("moments");
      }
      const xlo=sumMask(low,X), ylo=sumMask(low,Y), xb=low[n];
      for(const i of ids){
        const m=1<<i, opp=(X&m)?Y:(Y&m)?X:0;
        if(opp && !boundSum(opp,ceilRatio(6*incoming[i],8*xb)))return close("moments");
      }
      if(labels.includes(1)&&!boundSum(X,ceilRatio(3*rHi[0],4)))return close("moments");
      const Ixb=sumMask(hHi,X&active), Iyb=sumMask(hHi,Y&active);
      if(8*xlo*ylo+3*rLo[0]**2>6*Ixb || 3*rLo[1]**2>6*Iyb)return close("moments");
      for(const [k,lim] of [[0,ceilRoot(ceilRatio(6*Ixb-8*xlo*ylo,3))],[1,ceilRoot(2*Iyb)]]){
        const m=members[k], upper=sumMask(high,m), need=D-lim;
        if(upper<need)return close("moments");
        for(const i of ids)if(m&(1<<i))low[i]=Math.max(low[i],need-upper+high[i]);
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
  lower[n]=D/2;
  lower[n+1]=floorRatio(5*D,6);
  upper[n]=ceilRatio(6*D,11);upper[n+2]=ceilRatio(D,2);
  visit(lower,upper,0);
  const leafCount = Object.values(stats.exclusions).reduce((s,v)=>s+v,0);
  if (2*leafCount !== stats.nodes+1) throw Error("incomplete subdivision");
  return {labels,activeMask:active,...stats};
}


function unequalShapes(){
  const output=[],bit=(m,t)=>(m&(1<<(t-1)))!==0;
  const count=m=>m.toString(2).replaceAll('0','').length;
  for(let marks=0;marks<128;marks++){
    if(bit(marks,4)||count(marks)<4||(!bit(marks,2)&&!bit(marks,6))||(!bit(marks,1)&&!bit(marks,5)))continue;
    for(let model=marks;model<128;model++){
      if((model&marks)!==marks)continue;
      const labels=[1,2,3,4,5,6,7].filter(t=>bit(model,t)),active=labels.reduce((m,t,i)=>m|(bit(marks,t)?1<<i:0),0);
      output.push({labels,active,marks,model,k:count(marks),extra:count(model^marks)});
    }
  }
  return output;
}



const which=process.argv[2];
if(which&&!["branch","catalogue"].includes(which))throw Error("expected branch or catalogue");
const models=unequalShapes().filter(c=>c.extra>=2&&c.labels.includes(1));
if(models.length!==54)throw Error("incomplete marked model set");
const out={};for(const mode of which?[which]:["branch","catalogue"]){
  const make=mode==="branch"?buildSquareBranches:buildCoverCatalogue;
  out[mode]=models.map(c=>({...c,...certifyMask(c.labels,c.active,make(c.labels),mode,false)}));
}
console.log(JSON.stringify(out,null,2));
