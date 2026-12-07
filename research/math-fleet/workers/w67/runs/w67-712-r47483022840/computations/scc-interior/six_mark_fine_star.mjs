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

function certifyMask(labels, active, local, replay, threshold = [17,10], massNumerator=18, massDenominator=5, prefix='') {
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
  const constraints = [[full, totalLower, 2*D], ...members.map(m => [m,0,D]),
    ...members.map(m => [full^m,totalLower-D,n*D]), ...activeIds.map(i => [(7^labels[i])<<n,0,D])];
  const difference = local.markedPairs.map(([a, b]) => (members[a]^members[b]) & active);
  const triples = local.faces.map(f => f.kind === 0 ? [f.first,f.second,n+f.marked] :
    [f.first,n+local.markedPairs[f.marked][0],n+local.markedPairs[f.marked][1]]);
  const kz=activeIds.length,sep=ids.flatMap(i=>ids.filter(j=>j>i).map(j=>[i,j])),known=marked.map(k=>activeIds.reduce((m,i,t)=>m|((labels[i]&(1<<k))?0:1<<t),0));
  if(kz!==6||labels.length!==7)throw Error('six opposite marks and seven signatures required');constraints.push([7<<n,0,3*D/2]);
  let unary=0; if(!/^[01]*$/.test(prefix))throw Error('binary prefix required'); const stats = {nodes:0, depth:0, exclusions:{linear:0, moments:0, pair:0, local:0,singletons:0}};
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
      const zFloor=floorRatio(23*D*D,50),zBigFloor=floorRatio(23*D*D,150);
      const upperProducts=rHi.map((r,j)=>high[n+j]*r),upperProductSum=upperProducts.reduce((s,x)=>s+x,0);
      for(const j of marked){
        const need=Math.max(0,zBigFloor-upperProductSum+upperProducts[j]);
        if(need>high[n+j]*rHi[j])return close('moments');
        if(high[n+j])rLo[j]=Math.max(rLo[j],floorRatio(need,high[n+j]));
        if(rHi[j])low[n+j]=Math.max(low[n+j],floorRatio(need,rHi[j]));
        const lowSum=sumMask(low,members[j]);
        for(const i of ids)if(members[j]&(1<<i))high[i]=Math.min(high[i],D-rLo[j]-lowSum+low[i]);
      }
      if(low.some((v,i)=>v>high[i])||rLo.some((v,j)=>v>rHi[j]))return close('linear');
      const phi = rHi.map((u,j) => {
        const t = Math.max(rLo[j],Math.min(u,2*D/3));
        return 4*D*t-3*t*t;
      });
      const zBLo=Math.max(zBigFloor,rLo.reduce((s,r,j) => s+low[n+j]*r, 0));
      const zBHi = Math.min(D*D/4,
        rHi.reduce((s,r,j) => s+high[n+j]*r,0),
        Math.max(...pack.map(w => ceilRatio(w.reduce((s,v,j) => s+v*rHi[j]*D,0),2))));
      const dBLo = rLo.reduce((s,r,j) => s+low[n+j]*r*r,0);
      const incoming = labels.map(sig =>
        Math.min(zBHi, rHi.reduce((s,r,j) => s+((sig & (1<<j)) ? high[n+j]*r : 0),0)));
      const hHi = labels.map((sig,i) => active & (1<<i) ?
        high[i]*Math.min(D-sumMask(low,(7^sig)<<n),ceilRoot(2*incoming[i])) : 0);
      const zALo = Math.max(zBLo,floorRatio(zFloor,2),zFloor-zBHi,...forced.map(([i,j]) => floorRatio(4*low[i]*low[j],3)));
      const zAHi = Math.min(D*D/3, D*D/2-zBLo, ceilRatio(2*D**3-3*dBLo,6*D),
        ceilRatio(phi.reduce((s,v,j) => s+high[n+j]*v,0),2*D),
        ceilRatio(Math.max(...pack.map(w => w.reduce((s,v,j) => s+v*D*phi[j],0))),4*D),
        sumMask(hHi,active));
      if (zAHi+zBHi < zFloor || zBLo >2*zAHi || zALo > zAHi || zBLo > zBHi || zALo+zBLo >= D*D/2 || hHi.some(v => v < 0)) {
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
      const rmHi=ids.map(i=>active&(1<<i)?Math.max(0,Math.min(D-sumMask(low,(7^labels[i])<<n),ceilRoot(2*incoming[i]))):0);
      const mm=[...ids.map(i=>6*incoming[i]-3*rALo[i]**2),
        ...marked.map(j=>6*Math.min(sumMask(hHi,full^members[j]),zAHi-sumMask(hLo,members[j]))-3*rLo[j]**2)];
      if(mm.some(x=>x<0))return close("moments");
      const capFace=(i,j,allow,side,limit,xBudget)=>{
        if(!allow||8*low[i]*low[j]>xBudget)return 0;
        let out=side;if(low[i])out=Math.min(out,ceilRatio(mm[j],8*low[i]));
        if(low[j])out=Math.min(out,ceilRatio(mm[i],8*low[j]));
        return Math.min(out,limit);
      };
      for(let z=0;z<kz;z++){
        let cap=missingSyms[z];if(!cap)continue;
        const t=activeIds[z],xBudget=6*high[t]*rmHi[t];
        for(const j of marked){
          if(!(labels[t]&(1<<j)))continue;
          let dist=high[t];for(const b of activeIds)if(!(labels[b]&(1<<j)))dist+=high[b];
          const a=n+j;
          for(const b of activeIds){
            if(labels[b]&(1<<j))continue;
            const tb=3*sumMask(high,(labels[t]^labels[b])<<n);
            if(8*low[t]*low[b]<=mm[a]&&8*low[a]*low[b]<=mm[t]&&8*low[a]*low[t]<=mm[b]&&8*low[a]<=tb)continue;
            const g1=capFace(a,t,8*low[t]<=3*dist,D,cap,xBudget),g2=capFace(a,b,8*low[b]<=3*dist,D,cap,xBudget),g3=capFace(t,b,true,ceilRatio(tb,8),cap,xBudget);
            cap=Math.min(cap,Math.max(g1,g2,g3));if(!cap)break;
          }
          if(!cap)break;
        }
        missingSyms[z]=cap;
      }
      const extra=low.slice(n).some(v=>2*v>D)?0:Math.max(0,...missingSyms.map(u=>u-D/2));
      const pot=known.reduce((z,mask,j)=>{const h=2-Array.from({length:kz},(_,i)=>((mask>>i)&1)).reduce((a,b)=>a+b,0);return z+h*(h>0?high[n+j]:low[n+j]);},0)
        +activeIds.reduce((z,i)=>z+D-rALo[i],0)+missingSyms.reduce((z,u)=>z+Math.min(u,D/2),0)+extra;
      const hiAtom=Math.max(...activeIds.map(i=>high[i])),missingResidual=Math.max(0,zALo-activeIds.reduce((s,i)=>s+high[i]*rALo[i],0));
      if(!hiAtom||massDenominator*(pot-floorRatio(missingResidual,hiAtom))<=2*massNumerator*D) return close("linear");
      const caps=activeIds.map((t,z)=>{const j=known.indexOf(1<<z);return j>=0?high[n+j]:missingSyms[z];});
      const smin=activeIds.map((t,z)=>{const j=known.indexOf(1<<z);return j>=0?low[n+j]:0;});
      const maxKnown=Math.max(...smin),heavyOther=marked.some(j=>low[n+j]*2>D&&((known[j]&(known[j]-1))!==0)),step=D/12;
            const liveCap=activeIds.map((row,t)=>D-known.reduce((a,mask,j)=>a+(((mask&(1<<t))&&mask!==(1<<t))?low[n+j]:0),0));
      const knownPenalty=known.reduce((z,mask,j)=>{let k=0;for(let v=mask;v;v&=v-1)k++;return z+Math.max(0,k-2)*low[n+j];},0);
      const baseCap=kz*D-activeIds.reduce((z,i)=>z+rALo[i],0)-floorRatio(missingResidual,hiAtom);
      const required=2*massNumerator*D/massDenominator-baseCap+knownPenalty;
      let singUpper=0;
      for(let i=0;i<kz;i++){
        const maxI=heavyOther?Math.min(D/2,caps[i]):caps[i];
        if(maxI<maxKnown||!maxI)continue;
        if(singUpper>required)break;
        for(let start=0;start<=maxI;start+=step){
          const h=Math.max(start,maxKnown),u=Math.min(start+step,maxI);
          if(h>u)continue;const rt=Math.min(rmHi[activeIds[i]],liveCap[i]-h);if(rt<0)continue;let allowed=true,cost=u;
          const priced=[],choices=[];
          for(let j=0;j<kz;j++)if(j!==i){
            const t=activeIds[i],b=activeIds[j],dist=3*sumMask(high,(labels[t]^labels[b])<<n);
            const div=(x,k)=>k?ceilRatio(x,k):D,ci=8*low[t],cj=8*low[b];
            let a1=16*low[t]<=9*high[b]&&8*h*low[t]<=6*hHi[b]?Math.min(div(mm[t],8*h),div(6*rt,8),Math.max(0,liveCap[j]-(high[b]?floorRatio(4*h*low[t],3*high[b]):0))):0;
            let a2=16*low[b]<=9*high[t]&&8*h<=6*rmHi[b]?Math.min(div(mm[b],8*h),div(6*high[t]*rt,cj),Math.max(0,liveCap[j]-floorRatio(4*h,3))):0;
            let b1=8*h<=dist&&8*low[b]<=6*rt&&8*h*low[b]<=mm[t]&&8*h*low[t]<=mm[b]?div(dist,8):0;
            let b2=8*low[t]<=6*rmHi[b]?Math.min(div(dist,8),div(mm[t],cj),div(mm[b],ci),Math.max(0,liveCap[j]-floorRatio(4*low[t],3))):0;
            const v=Math.min(D/2,u,caps[j],Math.max(a1,a2,b1,b2));
            if(v<smin[j]){allowed=false;break;}cost+=v;
            choices.push([Math.min(v,a1),Math.min(v,a2),Math.min(v,b1),Math.min(v,b2),low[b]]);
            if(v>b2){let rate=8*D;
              if(a1>b2)rate=Math.min(rate,ci);if(a2>b2)rate=Math.min(rate,cj);
              if(b1>b2)rate=Math.min(rate,floorRatio(8*low[t]*low[b],v));
              if(rate>0)priced.push([v-b2,rate]);
            }
          }
          if(allowed){
            if(cost<=required||cost<=singUpper){singUpper=Math.max(singUpper,cost);continue;}
            const gross=cost,budget=6*high[activeIds[i]]*rt;
            for(const [,rate]of priced){
              const reduction=priced.reduce((s,[v,c])=>s+v*Math.min(c,rate),0)-budget;
              if(reduction>0)cost=Math.min(cost,gross-floorRatio(reduction,rate));
            }
            if(cost<=required||cost<=singUpper){singUpper=Math.max(singUpper,cost);continue;}
            const den=8*D,t=activeIds[i],lb=low[t],li=mm[t];
            for(const px of [0,2,4,8,12,20])for(const pi of [0,2,4,8,12,20]){
              if(!px&&!pi)continue;let obj=den*u+px*budget+pi*li;
              for(const [a1,a2,b1,b2,q] of choices){
                const opt=Math.max(0,(den-8*px*lb-8*pi*h)*a1,(den-8*px*q)*a2,den*b1-8*px*lb*q-8*pi*h*q,(den-8*pi*q)*b2);
                obj+=opt;
              }
              cost=Math.min(cost,ceilRatio(obj,den));
            }
            singUpper=Math.max(singUpper,cost);if(singUpper>required)break;
          }
        }
      }
      const nonSingle=known.reduce((s,mask,j)=>{let pop=0;for(let v=mask;v;v&=v-1)pop++;if(pop===0)throw Error("known empty signature");return s+Math.max(0,pop-2)*low[n+j];},0);
      const activeCap=kz*D-activeIds.reduce((s,i)=>s+rALo[i],0)-floorRatio(missingResidual,hiAtom);
      if(massDenominator*(activeCap+singUpper-nonSingle)<=2*massNumerator*D)return close('singletons');
      if(2*sumMask(low,7<<n)>3*D){
        const sigs=activeIds.map(i=>labels[i]); if(kz===6||![3,5,6,7].every(v=>sigs.includes(v)))return close("linear");
        const slot=[1,2,4].findIndex(v=>sigs.includes(v));if(slot<0)return close("linear");
        low[n+slot]=Math.max(low[n+slot],D/2);
        for(const j of marked)if(j!==slot)high[n+j]=Math.min(high[n+j],D/2);
      }
      const residualLo=[...rALo,...rLo],residualHi=[...rmHi,...rHi];
      const incomingMask=[...labels.map(x=>x<<n),...marked.map(i=>(full^members[i])&active)];
      const totalH=sumMask(high,active|(7<<n))-floorRatio(2*(zALo+zBLo),D);
      if(totalH<0)return close("moments");
      const distance=(a,b,c,d)=>Math.max(0,a-d,c-b);
      for(const i of coordinates){
        const slo=sumMask(low,incomingMask[i]),shi=sumMask(high,incomingMask[i]);
        const gap=distance(slo,shi,residualLo[i],residualHi[i]);
        if(gap*gap>totalH*shi)return close("moments");
      }
      const radialCap=(i,j)=>{
        const L=incomingMask[i]&~incomingMask[j],R=incomingMask[j]&~incomingMask[i],G=sumMask(high,incomingMask[i]&incomingMask[j]);
        const lx=sumMask(low,L),ly=sumMask(low,R),hx=sumMask(high,L),hy=sumMask(high,R);
        const gap=distance(lx-hy,hx-ly,residualLo[i]-residualHi[j],residualHi[i]-residualLo[j]);
        const corr=totalH?floorRatio(3*gap*gap,totalH):gap?3*D*D:0;
        return Math.min(3*(hx+hy)-corr,6*(ceilRoot((G+hx)*(G+hy))-G));
      };
      budget = [...ids.map(i => 6*incoming[i]-3*rALo[i]**2),
        ...marked.map(j => 6*Math.min(sumMask(hHi,full^members[j]),zAHi-sumMask(hLo,members[j]))-3*rLo[j]**2),
        ...local.markedPairs.map(([i,j])=>radialCap(i+n,j+n)),
        D**3-3*dBLo-3*dALo, (4*zBHi-2*zALo)*D-3*dBLo, (4*zAHi-2*zBLo)*D-3*dALo,
        ...sep.map(([i,j])=>radialCap(i,j))];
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
    if(depth<prefix.length){unary++;if(prefix[depth]==="0")visit(low.slice(),left,depth+1);else visit(right,high.slice(),depth+1);return;}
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
  if (2*leafCount !== stats.nodes+1-unary) throw Error("incomplete subdivision");
  return {labels,activeMask:active,prefix,unary,...stats};
}



function cases(){const res=[],seen=new Set(),all=[1,2,4,3,5,6,7],perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,1,0],[2,0,1]];
for(const missing of [-1]){
const L=all.filter(x=>x!==missing);
for(let m=0;m<(1<<L.length);m++){const M=L.filter((v,i)=>m>>i&1);if(M.length!==6)continue;const ids=perm.map(p=>{const sig=x=>p.reduce((a,v,i)=>a+((x>>i&1)<<v),0);return [L,M].map(a=>a.map(sig).sort().join("")).join(":")}).sort();if(seen.has(ids[0]))continue;seen.add(ids[0]);res.push([L,m]);}}
return res;}

export {buildSquareBranches,certifyMask,cases};
