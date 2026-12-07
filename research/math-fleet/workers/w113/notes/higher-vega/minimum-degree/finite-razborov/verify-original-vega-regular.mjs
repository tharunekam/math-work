import {readFileSync} from 'node:fs';
import {characterize} from './verify-hard-boundary-models.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
function physicalAdj(){function edge(i,j){if(i>j)return edge(j,i);if(i===j)return false;if(j<8)return j-i>=3&&j-i<=5;if(i<8)return j<14&&(j-8)%3===Math.floor(i/3);if(j<14)return j-i===1||j-i===5;return i<14?(i-8)%2===j-14:i===14&&j===15;}return Array.from({length:16},(_,i)=>Array.from({length:16},(_,j)=>j).reduce((s,j)=>s|(+edge(i,j)<<j),0));}
function identify(m,rows,include){
 const sites=m.sites,n=sites.length,edges=m.edge_pairs??m.edges;
 const A=sites.map(s=>sites.map(t=>edges.some(([u,v])=>u===s&&v===t||u===t&&v===s)));
 const B=include.map(i=>include.map(j=>Boolean(rows[i]>>j&1)));
 const deg=arr=>arr.map(z=>z.filter(Boolean).length),da=deg(A),db=deg(B),sorted=a=>a.slice().sort((x,y)=>x-y).join(',');
 if(sorted(da)!==sorted(db))return null;
 const nb=(adj,d,i)=>sorted(d.filter((_,j)=>adj[i][j]));
 const domain=sites.map((_,i)=>include.flatMap((_,j)=>da[i]===db[j]&&nb(A,da,i)===nb(B,db,j)?[j]:[]));
 const p=Array(n).fill(-1),used=new Set();
 function go(k){
  if(k===n)return true;let choice=null,ix;
  for(let i=0;i<n;i++)if(p[i]<0){const v=domain[i].filter(j=>!used.has(j)&&p.every((z,t)=>z<0||A[i][t]===B[j][z]));if(choice===null||v.length<choice.length){choice=v;ix=i;}}
  for(const z of choice){p[ix]=z;used.add(z);if(go(k+1))return true;p[ix]=-1;used.delete(z);}return false;
 }
 return go(0)?p.map(i=>include[i]):null;
}
function binding(regular,double,reference) {
 const rows=physicalAdj(),bits=Array.from({length:16},(_,i)=>i),out=[];
 const models=regular.models.map(x=>x.model).concat(double.models);
 for(const [k,m]of models.entries()){
  const found=[];for(let mask=0;mask<65536;mask++){
   const include=bits.filter(i=>mask>>i&1);if(include.length!==m.sites.length)continue;
   const perm=identify(m,rows,include);if(perm)found.push({mask,physical:perm});
  }
  if(found.length!==[4,2,2,1][k])throw Error('induced host supports');
  const phys=found[0].physical,weights=bits.map(i=>{const j=phys.indexOf(i);return j<0?0:m.weights[j];});
  const degrees=bits.map(i=>weights.reduce((s,w,j)=>s+((rows[i]>>j&1)?w:0),0));
  if(phys.some(i=>degrees[i]!==m.degree))throw Error('original weighted degrees');
  const vertices=bits.filter(i=>weights[i]>0),edges=[];for(let i=0;i<vertices.length;i++)for(let j=0;j<i;j++)if(rows[vertices[i]]>>vertices[j]&1)edges.push([j,i]);
  const half=characterize(vertices,vertices.map(i=>weights[i]),edges);
  if(half.energy.join('/')!==m.half.energy.join('/')||half.distinct_vertices!==m.half.distinct_vertices||half.minimizing_vertices.length!==m.half.minimizing_vertices.length||half.maximal_faces.length!==m.half.maximal_faces.length)throw Error('original native labeling half replay');
  out.push({degree:m.degree,total:m.total,edges:edges.length,all_induced_supports:found,canonical_original_weights:weights,original_weighted_degrees:degrees,half});
 }
 return {schema:'w113-original-regular-vega-three-1',reference,original_rows:rows,models:out};
}
const reference={"commit":"45510bb21977e73aa4b4d23fec9efdfa7941b35f","path":"research/math-fleet/workers/w113/notes/higher-vega/capacity-price-cones/generate-price-forest.mjs","blob":"5ae3303e55e32b94f9fd02c9b7750046b0d74051"};
console.log(JSON.stringify(binding(read('./hard-boundary-models.json'),read('./double-neighbor-models.json'),reference),null,2));
