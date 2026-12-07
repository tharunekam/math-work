import {readFileSync} from 'node:fs';
import {physicalAdj,blocks} from '../capacity-price-cones/generate-price-forest.mjs';
import {clipPoly} from './replay-positive-cones.mjs';
import {faceFacets} from './replay-price-faces.mjs';
import {pyramidRows} from './linear-price-hulls.mjs';
const data=JSON.parse(readFileSync(new URL('physical-regions.json',import.meta.url)));
const p={sites:data.sites,vertices:data.rays},adj=physicalAdj(),B=blocks(p,adj),I=668;
const ext=B.owner(I).concat(B.choices(I,1,10).map(([,r])=>r.map(x=>-x)),B.fail(I,0));
const rows=B.base.concat(ext),V=clipPoly(p,B.base,ext,4000).vertices,P=[],labels=[45,35,39];
let F=V.map((_,i)=>i);
for(const [i,j] of [6,7,15].entries()){
  const f=faceFacets(V,rows,F).find(([id])=>id===labels[i]);
  if(!f||!F.includes(j)||f[1].includes(j))throw Error('invalid real opposite facet');
  P.push(j);F=f[1];
}
const W=P.concat(F).map(i=>V[i]);if(W.length!==221)throw Error('different source geometry');
const view={p,adj,V,F,P,W,rows,plane:{pyramidRows},faces:{faceFacets},raw:{clipPoly}};
const splitCore=function(a,numer=25,den=26){const f=a.plane.pyramidRows(a.V,a.F,a.P,a.rows,a.faces.faceFacets),ids=[0,1];const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;},sum=v=>v.reduce((s,x)=>s+x,0),dot=(v,w)=>v.reduce((s,x,k)=>s+x*w[k],0);let L=1n;const coeff=ids.map(k=>{const v=a.V[a.P[k]],d=BigInt(dot(f[k],v)),s=BigInt(sum(v));if(d<=0n)throw Error('bad apex normal');const g=gcd(s,d);L=L*(d/g)/gcd(L,d/g);return [s/g,d/g];});let row=a.p.sites.map((_,j)=>BigInt(den)*ids.reduce((z,i)=>z+(L/coeff[i][1])*coeff[i][0]*BigInt(f[i][j]),0n)-BigInt(numer)*L);const d=row.reduce(gcd,0n);row=row.map(x=>Number(x/d));const H=a.raw.clipPoly({sites:a.p.sites,vertices:a.W},f,[row],6500).vertices,R=a.raw.clipPoly({sites:a.p.sites,vertices:a.W},f,[row.map(x=>-x)],6500).vertices;const labels=[[9],[3,5],[12],[14],[8,10]],complete=labels.every((c,i)=>c.every(u=>labels[(i+1)%5].every(v=>(a.adj[u]>>v)&1)));if(!complete)throw Error('bad induced core');const tests=H.every(v=>labels.every(g=>5*den*g.reduce((r,i)=>r+v[a.p.sites.indexOf(i)],0)>=numer*sum(v)));return {row,cap:H,rest:R,complete,originalMassTests:tests};};
const answer=splitCore(view,19,23);
if(!answer.originalMassTests||!answer.complete||answer.cap.length!==440||answer.rest.length!==657)throw Error('failed original core-bound checks');
console.log(JSON.stringify({mask:22526,I,U:0,opposite_facet_labels:labels,apices:P,input_rays:W.length,
class_mass_at_least:[19,115],classes:[[9],[3,5],[12],[14],[8,10]],directed_consecutive_joins_verified:true,
signed_original_cut:answer.row,covered_cap_rays:answer.cap.length,other_rays:answer.rest.length,
verified_integral_class_inequalities:5*answer.cap.length,
general_theorem:'ab193554dc168e53c14ac59281f02310ee8cff73'},null,2));
