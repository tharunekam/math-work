'use strict';
const {coarse,search,solve}=require('./pair-moment-margin.cjs');
const D=322560000000000000n,U=179920412317534044n,Q=10n**10n,q=5577889756n,S=10n**32n;
function descriptors(od,os,extra){
  const c=(name,coeff,value)=>({name,coeff,value});
  const vars=[
    c('five-star',[0,0,0,0,0,21],(e,s)=>s),
    c('edge',[0,35],e=>e),
    c('negative constant',[-1],()=>-1),
    c('disjoint '+od,[0,0,od*70],(e,s,p0)=>od*p0),
    c('stationarity '+os,[0],(e,s,p0,p1)=>os*(9*p0-2*p1))];
  for(const z of extra){
    if(z && typeof z==='object'&&!Array.isArray(z)&&Number.isInteger(z.root)&&z.root>=0&&z.root<7&&Math.abs(z.sign)===1){const h=z.root,b=z.sign;vars.push(c('rooted four-type '+h+' sign '+b,[0],(e,s,p0,p1,p2,r)=>b===1?r.high[h]:-r.low[h]))}
    else if(z==='p2')vars.push(c('codegree second moment',[0,0,210],(e,s,p0,p1,p2)=>p2));
    else if(z==='cap')vars.push(c('tetrahedron codegree cap',[0,-140],(e,s,p0,p1,p2)=>-p2));
    else {const [u,v]=z;
      if(!Number.isInteger(u)||!Number.isInteger(v)||u<1||u>v||v>20)throw Error('bad tangent');
      vars.push(c('rooted tangent '+u+'/'+v,[0,-315*u**4],(e,s,p0,p1,p2)=>5*v**4*s-2*u**3*v*p2));
    }
  }return vars;
}
function at(co,p,t){return co.reduce((a,v,i)=>a+BigInt(v)*p**BigInt(i)*t**BigInt(5-i),0n)}
function optimize(physical,table,refined,od,os,extra,rootTable=new Map(),splits=new Map()){
  const vars=descriptors(od,os,extra),rows=physical.rows.flatMap(([e,s,p0,p1])=>{
    const p2=e*(e-1)/2-p0-p1,key=[e,s,p0,p1].join(','),k=[e,s].join(',');
    if((e>=16||s)&&!table.has(k))throw Error('lost coarse price');
    const root=rootTable.get(key),coarse=refined.get(key)??table.get(k)??U,split=splits.get(key);
    if(!split)return [{a:vars.map(v=>v.value(e,s,p0,p1,p2,root)),b:U-coarse,profile:[e,s,p0,p1]}];
    let mass=0;const expanded=Object.entries(split.bins).map(([v,b])=>{const h=Number(v);
      if(!root||BigInt(b.maximum)>coarse)throw Error('rooted conditional price outside the parent bound');
      const types=split.types||[split.type],values=types.length===1?[h]:[h%841-420,Math.floor(h/841)-420];
      if(types.length>2||types.some((type,i)=>values[i]<root.low[type]||values[i]>root.high[type]))throw Error('physical conditional root out of range');
      const local={low:root.low.slice(),high:root.high.slice()};types.forEach((type,i)=>{local.low[type]=local.high[type]=values[i]});mass+=b.labelled;
      return {a:vars.map(m=>m.value(e,s,p0,p1,p2,local)),b:U-BigInt(b.maximum),profile:[e,s,p0,p1],root_stat:h};
    });if(mass!==split.labelled||mass<=0)throw Error('incomplete marked projection');return expanded;
  });
  const w=vars.map(v=>at(v.coeff,q,Q));
  const {x,den,A,active,rounds}=search(rows,w.map(v=>Number(v)/Number(Q**5n)));
  const [dual,dualden]=solve(A.map((r,i)=>r.map((_,j)=>A[j][i])),w);
  if(dual.some(y=>y<0n))throw Error('invalid dual');
  const poly=Array(6).fill(0n);poly[0]=-U*den;poly[1]=D*den;
  vars.forEach((v,j)=>v.coeff.forEach((c,i)=>poly[i]+=BigInt(c)*x[j]));
  const floor=poly.slice(2).reduce((s,c,i)=>s+(c<0n?BigInt(i+2)*c:0n),poly[1]);
  if(floor<=0n)throw Error('monotonicity on [0,1]');
  let lo=0n,hi=S;while(hi-lo>1n){const mid=(hi+lo)/2n;if(at(poly,mid,S)>0n)hi=mid;else lo=mid}
  if(!(at(poly,lo,S)<0n&&at(poly,hi,S)>0n))throw Error('root bracket');
  let g=0n;for(const v of poly){let a=v<0n?-v:v,b=g;while(b){const r=a%b;a=b;b=r}g=a}
  return {variables:vars.map(v=>v.name),disjoint_sign:od,stationarity_sign:os,extra,numerators:x.map(String),denominator:String(den),polynomial_low_to_high:poly.map(v=>String(v/g)),upper:String(hi),lower:String(lo),scale:String(S),constraints:rows.length,rounds,dual:dual.map(String),dual_denominator:String(dualden),active:active.map(r=>({...r,b:String(r.b)}))};
}
module.exports={optimize,descriptors};
