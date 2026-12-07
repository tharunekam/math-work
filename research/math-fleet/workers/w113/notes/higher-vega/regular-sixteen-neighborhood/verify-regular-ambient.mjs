import {physicalAdj} from '../capacity-price-cones/generate-price-forest.mjs';
import {weights,neighbors,dot,sum} from './regular-sixteen-box.mjs';
const A=physicalAdj(), n=1<<16, independent=new Uint8Array(n), mass=new Uint16Array(n);
independent[0]=1;let alpha=0,extreme=[],total=1;
for(let mask=1;mask<n;mask++){
  const prev=mask&(mask-1), i=31-Math.clz32(mask^prev);
  mass[mask]=mass[prev]+weights[i];independent[mask]=Number(independent[prev]&&!(A[i]&prev));
  if(!independent[mask])continue;total++;
  if(mass[mask]>alpha){alpha=mass[mask];extreme=[];}
  if(mass[mask]===alpha)extreme.push(mask);
}
if(alpha!==21||extreme.length!==16||A.some(m=>!extreme.includes(m)))throw Error('wrong independence census');
const s=weights.map((v,i)=>3384>>i&1?v:i===13?4:0),bar=weights.map((v,i)=>v-s[i]);
if(sum(weights)!==62||sum(s)!==31||sum(bar)!==31||dot(s,neighbors(s))!==140||dot(bar,neighbors(bar))!==140||neighbors(weights).some(m=>m!==21))throw Error('invalid complementary halves');
const denominator=15376*27**2, numerator=280*27**2+742*27-61;
if(denominator!==11209104||numerator!==224093||50*numerator>=denominator)throw Error('invalid strict ambient bound');
console.log(JSON.stringify({mask:65535,independent_sets_including_empty:total,maximum_unscaled_independent_mass:alpha,
  extreme_open_neighborhoods:extreme,ordered_half_numerators:[140,140],ambient_mass_fraction:[1,27],unordered_energy_bound:[numerator,denominator]},null,2));
