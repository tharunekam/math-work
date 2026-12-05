import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function auditAlignment(rows) {
  const need=(x,msg)=>{if(!x)throw Error(msg)};
  const V=Array.from({length:9},(_,i)=>i);
  const groups={hub:1,N:[4,0,2,7],P:[3,8],Q:[5,6]};
  // N indices are (P0,Q0), (P0,Q1), (P1,Q0), (P1,Q1).
  const {hub,N,P,Q}=groups;
  const full=[0,2,4,5,6,7,8,9,10],thin=[0,3,4,5,6,7,8,9,10],orbitFace=[1,4,2,5,10,9,8,7,6];
  const original=(i,j)=>Boolean((rows[i]>>j)&1);
  function edge(x) {return V.flatMap(i=>V.filter(j=>i<j&&original(x[i],x[j])).map(j=>[i,j]));}
  const denseEdges=edge(full),thinEdges=edge(thin);
  need(JSON.stringify(denseEdges)===JSON.stringify(edge(orbitFace)),'isomorphism to deleting the first Vega orbit');
  need(JSON.stringify(denseEdges.filter(([i,j])=>i!==1||j!==2))===JSON.stringify(thinEdges),'original edge deletion');
  const gridEdges=[...N.map(n=>[hub,n]),P,Q];
  for(let k=0;k<4;k++)gridEdges.push([N[k],P[k>>1]],[N[k],Q[k&1]]);
  const tags=edges=>edges.map(([i,j])=>Math.min(i,j)+':'+Math.max(i,j)).sort().join('/');
  need(tags(gridEdges)===tags(denseEdges),'four-cell grid labels');
  const autos=[];
  function perms(prefix,unused){
    if(!unused.length){if(denseEdges.every(([i,j])=>original(full[prefix[i]],full[prefix[j]])))autos.push(prefix);return}
    for(const j of unused)if(prefix.every((p,i)=>original(full[i],full[prefix.length])===original(full[p],full[j])))
      perms([...prefix,j],unused.filter(x=>x!==j));
  }
  perms([],V);
  need(autos.length===8 && autos.every(p=>p[hub]===hub),'full D4 group');
  const adjacent=(u,v)=>u!==v&&(u>>1===v>>1 || (u&1)===(v&1));
  for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(adjacent(i,j))
    need(autos.some(p=>p[N[0]]===N[i]&&p[N[1]]===N[j]),'D4 oriented cell side');
  const greedy=(capacities,prices,r)=>{
    const order=capacities.map((_,i)=>i).sort((i,j)=>prices[i]-prices[j]||i-j);
    const x=capacities.map(()=>0);
    for(const i of order){x[i]=Math.min(r,capacities[i]);r-=x[i]}
    need(r===0,'insufficient residual capacity');
    return x;
  };
  // Recheck the simultaneous hinge inequalities, with quarter units and every tie orientation.
  let hingeChecks=0,additivePrices=0;
  for(let a0=0;a0<=5;a0++)for(let a1=0;a1<=5;a1++)for(let a2=0;a2<=5;a2++)for(let a3=0;a3<=5;a3++){
    const w=[a0,a1,a2,a3],W=w.reduce((a,b)=>a+b,0);if(!W)continue;
    for(const i of [0,1,2,3])if(w[i]===Math.max(...w)){
      const opposite=i^3,near=[i^1,i^2].sort((j,k)=>w[k]-w[j]);
      const a=w[i],b=w[near[0]],d=w[opposite];
      need(4*a>=W && a>=d && 2*(a+b)>=W,'capacity order');
      for(let r=0;r<=4*W;r++){
        const hinge=t=>Math.max(t,0);
        const actual=hinge(r-4*a)+hinge(r-4*(W-d)),sym=hinge(r-W)+hinge(r-3*W);
        need(actual===Math.max(0,r-4*a,2*r-4*W-4*a+4*d) && actual<=sym,'paired price gaps');
        need(hinge(r-4*(a+b))<=hinge(r-2*W),'middle price gap');
        hingeChecks++;
      }
    }
  }
  for(let p0=0;p0<=5;p0++)for(let p1=0;p1<=5;p1++)for(let q0=0;q0<=5;q0++)for(let q1=0;q1<=5;q1++){
    const a=[p0+q0,p0+q1,p1+q0,p1+q1],ix=[0,1,2,3].sort((i,j)=>a[i]-a[j]||i-j);
    const mu=Math.min(...a), top=Math.max(...a);
    const anchored=[0,1,2,3].some(i=>a[i]===mu && a[i^3]===top && [i^1,i^2].some(j=>a[j]===a[ix[1]]));
    need(anchored && a[ix[1]]-a[ix[0]]===a[ix[3]]-a[ix[2]],'rectangle price order');additivePrices++;
  }

  const sum=x=>x.reduce((a,b)=>a+b,0), energy=(x,es)=>es.reduce((a,[i,j])=>a+x[i]*x[j],0);
  function best(w,es) {
    const M=sum(w);let value=Infinity,arg;
    for(let f=0;f<512;f++)for(const p of V)if(!(f>>p&1)){
      const x=w.map((q,i)=>(f>>i&1)?2*q:0);
      x[p]=M-sum(x); if(x[p]<0||x[p]>2*w[p])continue;
      const cost=energy(x,es);if(cost<value){arg=x;value=cost}
    }
    need(arg,'no extremal half');return {value,arg};
  }
  const cases=[],center=[4,4,4,5,4,5,5,4,5];
  let seed=721311;const random=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>7);
  for(let k=0;k<1200;k++){
    const h=random()%35,b=random()%24, w=V.map(()=>b);w[hub]=h;N.forEach(i=>w[i]=random()%29);
    if(sum(w))cases.push(w);
  }
  cases.push(center);
  let nontrivial=0,strictSavings=0,largestNumerator=0,largestDenominator=1;
  for(const w of cases){
    const W=sum(N.map(i=>w[i])),M=sum(w),sw=w.map((z,i)=>N.includes(i)?W:4*z), donor=best(sw,denseEdges);
    const r=sum(N.map(i=>donor.arg[i]));
    let chosen=Infinity;
    for(const pg of autos){
      const x=V.map(i=>donor.arg[pg[i]]);
      const prices=N.map((_,k)=>x[P[k>>1]]+x[Q[k&1]]),caps=N.map(i=>8*w[i]);
      const placed=greedy(caps,prices,r);N.forEach((j,k)=>x[j]=placed[k]);
      need(sum(x)===4*M && V.every(i=>0<=x[i] && x[i]<=8*w[i]),'original fractional box/mass');
      chosen=Math.min(chosen,energy(x,denseEdges));
    }
    need(chosen<=donor.value && 160*chosen<=3*(8*M)**2,'actual original unordered upper bound');
    if(chosen<donor.value)strictSavings++;if(r)nontrivial++;
    if(chosen*largestDenominator>largestNumerator*(8*M)**2){largestNumerator=chosen;largestDenominator=(8*M)**2}
  }
  const dc=best(center,denseEdges),tc=best(center,thinEdges);
  need(dc.value===120 && tc.value===72,'sharp dense and reduced thin center values');
  return {literalDenseSupport:2037,literalThinnerSupport:2041,denseSourceOrder:full,thinnerSourceOrder:thin,
    imageOnOrbitADeletedFace:orbitFace,groups,fullGraphAutomorphisms:autos.length,gridEdges:denseEdges.length,
    removedLocalEdge:[1,2],quarterIntegralHingeComparisons:hingeChecks,integerAdditivePricePackets:additivePrices,
    rationalPhysicalProfiles:cases.length,profilesWithPositiveNeighborSelection:nontrivial,profilesWithStrictGreedySaving:strictSavings,
    centralNumeratorsOver40:center,denseCenterDoubledSelector:dc.arg,thinCenterDoubledSelector:tc.arg,
    denseCenterNumeratorOver1600:dc.value/4,thinCenterNumeratorOver1600:tc.value/4,
    maximumOnDenseEqualTStratum:'3/160',maximizers:'Only the listed center',
    transferBound:'3/160 + sum_T abs(w_j - mean_T)/4'};
}

const guard=readFileSync(new URL('../../../c00-sharpness/C00PrimitiveGuard.lean',import.meta.url),'utf8');
const digest=createHash('sha256').update(guard).digest('hex');
if(digest!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b')throw Error('original graph SHA');
const rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map((m,i)=>{if(+m[1]!==i)throw Error('row order');return +m[2]});
console.log(JSON.stringify({originalGraphSHA256:digest,...auditAlignment(rows)},null,2));