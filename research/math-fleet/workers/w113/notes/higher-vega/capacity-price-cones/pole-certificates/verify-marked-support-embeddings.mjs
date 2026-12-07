import {readFileSync,writeFileSync} from 'node:fs';
import {physicalAdj} from './verify-pole-physical-skeleton.mjs';
const read=(name)=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
const census=read('marked-host-support-certificate.json');
const H=census.original_rows,V=physicalAdj(),U=Array.from({length:16},(_,i)=>i),all=65535;
const pc=x=>{let r=0;for(;x;x&=x-1)r++;return r;};
const bit=x=>31-Math.clz32(x&-x);
function injective(A,mask,B,target) {
 const sites=U.filter(i=>mask>>i&1),D=U.map(i=>U.reduce((m,j)=>m|(+!!((target>>j&1)&&pc(B[j]&target)>=pc(A[i]&mask))<<j),0)),f=U.map(()=>-1);
 function visit(unplaced,unused){if(!unplaced)return f.slice();
 let sel=-1,opts=0;for(let rem=unplaced;rem;rem&=rem-1){const i=bit(rem),v=D[i]&unused;if(!v)return null;
 if(sel<0||pc(v)<pc(opts)||(pc(v)===pc(opts)&&pc(A[i]&unplaced)>pc(A[sel]&unplaced))){sel=i;opts=v;}}
 for(let rem=opts;rem;rem&=rem-1){const j=bit(rem),old=D.slice();f[sel]=j;
 for(let u=A[sel]&unplaced;u;u&=u-1)D[bit(u)]&=B[j];
 const g=visit(unplaced^(1<<sel),unused^(1<<j));if(g)return g;
 for(const i of sites)D[i]=old[i];f[sel]=-1;}return null;
 }
 const m=visit(mask,target);if(m){if(new Set(sites.map(i=>m[i])).size!==pc(mask)||sites.some(i=>m[i]<0||!(target>>m[i]&1)||
 sites.some(j=>(A[i]>>j&1)&&!(B[m[i]]>>m[j]&1))))throw Error('invalid injective map');}
 return m;
}
const classes=census.classes, edges=m=>U.reduce((a,i)=>a+((m>>i&1)?pc(H[i]&m):0),0)/2, maps=[], dominations=[];
for(const q of classes){const source=q.representative;const f=injective(H,source,V,all);if(f)maps.push({source,vega16_target:f.filter(x=>x>=0).reduce((m,x)=>m|1<<x,0),map:f});
 for(const z of classes)if(q.size===z.size&&edges(z.representative)>edges(source)){
 const g=injective(H,source,H,z.representative);if(g)dominations.push({source,marked_target:z.representative,map:g});}}
const covered=new Set(maps.map(q=>q.source));const max=classes.filter(q=>!covered.has(q.representative)&&!dominations.some(z=>z.source===q.representative)).map(q=>q.representative);
const packet={injective_into_Vega16:maps,same_cardinality_marked_containments:dominations,irreducible_new_by_equal_size_embeddings:max};
const raw=JSON.stringify(packet,null,2)+'\n',dest=new URL('marked-support-embedding-certificate.json',import.meta.url);
if(process.argv.includes('--generate'))writeFileSync(dest,raw);else if(raw!==readFileSync(dest,'utf8'))throw Error('embedding census differs');
console.log(JSON.stringify({into_Vega16:maps.map(q=>[q.source,q.vega16_target]),same_size_comparisons:dominations.map(q=>[q.source,q.marked_target]),remaining:max},null,2));
