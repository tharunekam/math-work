import {readFileSync} from 'node:fs';
import {physicalAdj} from '../capacity-price-cones/generate-price-forest.mjs';
import {endpoints} from './search-price-portfolios.mjs';

const x=JSON.parse(readFileSync(new URL('two-sharp-ray-match.json',import.meta.url))),adj=physicalAdj();
const nb=x.sites.map(i=>x.sites.reduce((s,j,k)=>s|(((adj[i]>>j)&1)<<k),0));
const H=x.sharpRays.map(v=>endpoints(v,nb,1)),match=[],hist={};
if(H.some(Y=>Y.length!==10))throw Error('original minimizer count');
for(const u of H[0])for(const v of H[1]){
  const z=u.y.reduce((s,y,j)=>s+y*v.dy[j],0);
  hist[z]=(hist[z]||0)+1;
  if(z===4)match.push([13*u.mask+u.k,13*v.mask+v.k]);
}
if(JSON.stringify(match)!==JSON.stringify(x.matched_endpoint_codes)||JSON.stringify(hist)!==JSON.stringify(x.ordered_mixed_numerators_over_100))throw Error('ordered control replay');
if(new Set(match.map(a=>a[0])).size!==10||new Set(match.map(a=>a[1])).size!==10)throw Error('matching is not bijective');
const mid=x.sharpRays[0].map((z,i)=>z+x.sharpRays[1][i]),T=endpoints(mid,nb,1);
if(T.length!==14||T.some(t=>25*t.y.reduce((s,y,j)=>s+y*t.dy[j],0)!==4*t.S*t.S))throw Error('middle equality');
console.log(JSON.stringify({original_sharp_rays:2,endpoints_each:10,mixed_controls:100,matching_size:10,midpoint_minimizers:14,histogram:hist}));
