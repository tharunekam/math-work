import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalAdj,blocks} from '../../capacity-price-cones/generate-price-forest.mjs';
const seed=JSON.parse(readFileSync(new URL('../../capacity-price-cones/24542-price-forest.json',import.meta.url)));
const A=physicalAdj(),B=blocks(seed,A);
const maps=new Map([[10,[0,1,3,4,7,8,6,10,5,9,2]],[14,[0,1,3,4,7,8,5,9,2,6,10]]]);
for(const [u,p] of maps){
 const sites=seed.sites.filter(i=>i!==u);
 assert.deepEqual([...p].sort((a,b)=>a-b),Array.from({length:11},(_,i)=>i));
 for(let i=0;i<11;i++)for(let j=0;j<i;j++)if(A[sites[i]]>>sites[j]&1){
   const delta=(p[i]-p[j]+11)%11;assert.ok(delta>=4&&delta<=7);
 }
}
const examples=[
 [7,14,[8,8,8,8,8,8,9,8,9,8,8,1],98863,5175625],
 [85,10,[31,25,16,32,16,25,33,17,2,17,25,25],143137,7260000],
 [87,10,[25,16,21,25,16,16,22,16,2,16,27,22],77209,3920000]
];
for(const [id,u,v,n,d] of examples){
 const code=seed.orbits[id],I=code>>12,U=code%4096;
 const rows=B.base.concat(B.owner(I),B.choices(I,1,10).map(([m,r])=>m&U?r:r.map(t=>-t)),B.fail(I,U)).filter(r=>r.some(x=>x!==0));
 const minimum=Math.min(...rows.map(r=>r.reduce((s,x,j)=>s+x*v[j],0)));assert.ok(minimum>0);
 const total=v.reduce((s,x)=>s+x,0),k=seed.sites.indexOf(u),eps=v[k],m=Math.min(...v.filter((x,j)=>j!==k));
 const D=seed.sites.reduce((s,i,j)=>s+v[j]*(A[u]>>i&1),0);assert.ok(eps>0&&7*eps<m);
 const N=BigInt(10*(total-eps)-6*m)**2n+2500n*BigInt(eps)*BigInt(D),den=5000n*BigInt(total)**2n;
 assert.equal(N*BigInt(d),den*BigInt(n));assert.ok(50n*N<den);
 console.log(JSON.stringify({id,deleted_site:u,minimum_signed_row:minimum,bound:[n,d]}));
}
