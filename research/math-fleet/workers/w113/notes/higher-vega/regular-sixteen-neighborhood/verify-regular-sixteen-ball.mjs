import {physicalAdj} from '../capacity-price-cones/generate-price-forest.mjs';

const weights = [1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1];
const centers = [[3384,13,4],[5639,13,4],[10552,10,4],[12807,10,4]];
const adj = physicalAdj();
const sum = v => v.reduce((a,b) => a+b,0);
const dot = (u,v) => u.reduce((a,x,i) => a+x*v[i],0);
const neighbors = v => adj.map(mask => v.reduce((total,x,i) => total+x*((mask>>i)&1),0));
const halves = centers.map(([mask,pivot,x]) => weights.map((w,i) => ((mask>>i)&1) ? w : i===pivot ? x : 0));
if(sum(weights)!==62 || neighbors(weights).some(x=>x!==21) ||
   halves.some(y=>sum(y)!==31 || dot(y,neighbors(y))!==140)) throw Error('original center mismatch');

function capacityVertices(t,p) {
  const collection=new Map();
  const add=q=>{if(sum(q)!==62*p || q.some(x=>x<0) ||
    q.reduce((s,x,i)=>s+Math.abs(x-p*weights[i]),0)>2*t)throw Error('invalid capacity');
    collection.set(q.join(','),q);};
  const base=weights.map(x=>p*x);
  add(base);
  for(let j=0;j<16;j++) {
    const candidates=weights.map((_,i)=>i).filter(i=>i!==j && base[i]<=t);
    function visit(next,saturated,loss) {
      const q=base.map((x,i)=>saturated.includes(i)?0:x);
      q[j]+=loss;
      add(q);
      if(loss<t) for(let i=0;i<16;i++) {
        if(i===j || saturated.includes(i) || base[i]<t-loss)continue;
        const v=q.slice();v[i]-=t-loss;v[j]+=t-loss;add(v);
      }
      for(let k=next;k<candidates.length;k++) {
        const i=candidates[k];
        if(loss+base[i]<=t)visit(k+1,saturated.concat(i),loss+base[i]);
      }
    }
    visit(0,[],0);
  }
  return Array.from(collection.values());
}

function fit(q,base,p) {
  const y=base.map((x,i)=>Math.min(p*x,q[i]));
  let remaining=31*p-sum(y);
  while(remaining>0) {
    const price=neighbors(y);
    let first=-1;
    for(let i=0;i<16;i++)if(y[i]<q[i] && (first<0 || price[i]<price[first]))first=i;
    if(first<0)throw Error('no feasible top-up');
    const taken=Math.min(remaining,q[first]-y[first]);y[first]+=taken;remaining-=taken;
  }
  if(sum(y)!==31*p || y.some((x,i)=>x<0||x>q[i]||!Number.isSafeInteger(x)))throw Error('invalid physical half');
  return y;
}

function run(t,p,expected) {
  const U=capacityVertices(t,p),H=halves.map(anchor=>U.map(q=>fit(q,anchor,p)));
  const N=H.map(Hs=>Hs.map(neighbors));
  let mx=-1,count=0,atBound=0,atBoundDiagonal=0;
  const denominator=8*(62*p)**2,orderedBoundTimes25=4*(62*p)**2;
  for(let i=0;i<U.length;i++)for(let j=0;j<=i;j++) {
    let v=0;
    for(let k=0;k<H.length;k++)v+=dot(H[k][i],N[k][j]);
    if(!Number.isSafeInteger(25*v)||25*v>orderedBoundTimes25)throw Error('failed real interpolation control');
    if(25*v===orderedBoundTimes25){atBound++;if(i===j)atBoundDiagonal++;}
    mx=Math.max(mx,v);count++;
  }
  if(U.length!==1081 || count!==584821 || mx!==expected)throw Error('census or direct arithmetic mismatch');
  return {transfer_units:[t,p],vertices:U.length,fitted_original_halves:H.length*U.length,unordered_mixed_controls:count,
    maximum_sum_ordered_mixed:mx,unordered_energy_bound:[mx,denominator],equal_threshold_pairs:atBound,equal_threshold_diagonals:atBoundDiagonal};
}
console.log(JSON.stringify({physical_mask:65535,total_weight:62,weighted_degree:21,original_weights:weights,
  base_endpoint_encodings:centers,closed_l1_radius:[344,5425],large:run(344,175,18835600),
  strict_l1_radius:[1,16],strict:run(31,16,157248)},null,2));
