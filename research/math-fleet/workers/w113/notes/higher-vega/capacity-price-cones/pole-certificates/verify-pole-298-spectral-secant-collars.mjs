import {readFileSync} from 'node:fs';
import {exactPhysical, physicalAdj, vHull, witnessData} from './verify-pole-physical-skeleton.mjs';

const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), 'utf8'));
function certify(read, exactPhysical, physicalAdj, vHull, witnessData) {
  const assert = (yes, message) => { if (!yes) throw Error(message); };
  const frac = (a, b=1) => [BigInt(a), BigInt(b)];
  const times = (x,y) => [x[0]*y[0],x[1]*y[1]];
  const add = (x,y) => [x[0]*y[1]+y[0]*x[1],x[1]*y[1]];
  const less = (x,y) => x[0]*y[1] < y[0]*x[1];
  const equal = (x,y) => x[0]*y[1] === y[0]*x[1];
  const source = read('pole-physical-skeleton-input.json').find(p=>p.u===63);
  const G = physicalAdj();
  const V = vHull(exactPhysical(63,source)).V;
  const sums = V.map(w=>w.reduce((a,b)=>a+b,0));
  assert(V.length===14367 && Math.max(...sums)===280,'original ray list');
  const zeros=[], attained=[];
  V.forEach((w,i)=>{
    const h=witnessData(w,G);
    const n=2*h.D, d=200*h.W**2;
    if(n===0)zeros.push(i);
    else {
      assert(n>0 && 625*n>=d,'physical endpoint lower bound');
      if(625*n===d)attained.push(i);
    }
  });
  assert(zeros.length===26 && attained.join()==='10686,11221,11576,11577,11578,11587,11588,11589','original endpoint identities');
  const spec=read('pole-298-spectral-replay.json'), previous=read('pole-298-global-physical-replay.json');
  const cases=read('pole-298-all-segments-replay.json');
  assert(cases.all_unordered_segments===V.length*(V.length-1)/2,'original segment count');
  assert(['inherited_hull','strict_primary','strict_table','strict_residual','balanced_remaining'].reduce((n,k)=>n+cases[k],0)===cases.all_unordered_segments,'exhaustive cases');
  const K=spec[0].positive_reciprocal_16_ceiling;
  assert(K===643097 && spec[0].strictly_dominant_scalings===12777 && spec[0].zero_rows.length===15 && spec[0].retained===12792,'original positive margins');
  assert(previous.original_positive_hulls.length===5 && previous.least_positive_sharp_cross==='19153/241200','zero cross graph');
  const pair=previous.extra_zero_pair;
  assert(pair.join()==='11991,11997','two exceptional rays');
  const z=[2,2,0,2,2,0,0,0,0,0,4,0,0,6,0,2];
  const q=z.reduce((a,b)=>a+b,0);
  const az=G.map(mask=>z.reduce((a,b,j)=>a+(mask>>j&1)*b,0));
  const cost=z.reduce((a,b,j)=>a+b*az[j],0);
  for(const i of pair)assert(sums[i]===20 && q===20 && z.every((a,j)=>a>=0&&a<=2*V[i][j]),'physical exceptional half');
  assert(4*q*q-25*cost===400,'constant exceptional margin');
  const g=frac(1,1300000000000), cross=frac(19153,241200);
  const upper=frac(199,20000), small=frac(1,30000), other=frac(1,10000000);
  const u2=times(frac(200*K),g);
  assert(less(u2,times(upper,upper)),'positive-row mass');
  assert(less(times(frac(100),g),times(cross,times(small,small))),'disjoint zero pair');
  assert(less(times(frac(400),g),times(cross,other)),'exceptional separation');
  assert(less(add(g,times(frac(1,2),add(upper,other))),frac(1,200)),'exceptional half remains strict');
  assert(less(add(g,add(upper,times(frac(15),small))),frac(4,115)),'clique core remains above 19/115');
  assert(less(add(frac(1,4),add(upper,times(frac(15),small))),frac(1)),'a remaining balanced zero row');
  const B=280, t=frac(1,320);
  assert(less(add(g,times(frac(1,2),t)),frac(1,625)),'strict endpoint collar');
  assert(less(add(g,t),frac(4,115)),'balanced endpoint collar');
  assert(less(g,times(frac(1,100*B**2),times(t,t))),'nonnegative integral pair');
  assert(less(g,frac(25,3200n*BigInt(B)**4n)),'negative cross determinant');
  assert(less(g,frac(80219,500000000000)),'strict hulls');
  assert(equal(frac(400,200*20**2),frac(1,200)),'physical normalization');
  return {original_rays:V.length,zero_direct_rays:zeros,least_strict_direct_deficit:'1/625',attained,
    original_spectral_hull:12792,positive_rows:12777,positive_reciprocal_ceiling:K,
    exceptional_rays:pair,primitive_masses:pair.map(i=>sums[i]),common_doubled_half:z,
    exceptional_deficit:'1/200',all_original_segments:cases.all_unordered_segments,
    complete_balanced_pentagon_pieces:5,physical_ambient_TV:'1/1300000000000',
    guaranteed_strict_deficit_after_transport:'1/2600000000000'};
}
console.log(JSON.stringify(certify(read,exactPhysical,physicalAdj,vHull,witnessData),null,2));
