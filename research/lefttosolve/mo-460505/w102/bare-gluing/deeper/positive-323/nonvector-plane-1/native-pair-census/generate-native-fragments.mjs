import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {resolve} from 'node:path';

export function generateNativeFragments(catalogue,minSize){
 const n=2187,a=new Int16Array(n*n),mod=new Int16Array(n),o=new Int16Array(n),db=new Int16Array(n*n);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)a[i*n+j]=3*a[(i/3|0)*n+(j/3|0)]+(i+j)%3;
 for(let i=0;i<n;i++){o[i]=a[i*n+i];mod[i]=Math.min(i,o[i]);}for(let i=0;i<n;i++)for(let j=0;j<n;j++)db[i*n+j]=a[i*n+o[j]];
 const D=new Int16Array(n).fill(-1);D[1]=D[2]=0;
 const enc=v=>v.reduce((a,b)=>3*a+b,0);for(const [i,j,k]of catalogue.specification){const pts=[[i,0],[j,0],[k,1]].map(([v,w])=>enc(catalogue.rows[v].concat((catalogue.phases[v]+w)%3)));const t=a[pts[0]*n+a[pts[1]*n+pts[2]]];for(const x of pts)for(const y of pts)if(x!==y)D[db[x*n+y]]=t;}
 const indexed=new Map(),marks=new Uint32Array(n);let stamp=0,seeds=0;
 const earlier=(x,y)=>{for(let i=0;i<x.length;i++)if(x[i]!==y[i])return x[i]<y[i];return false;};
 for(let d=1;d<n;d++)if(d===mod[d]&&D[d]>=0)for(let z=1;z<n;z++){
  if(z===d)continue;seeds++;stamp++;const pts=[0,d,z];for(const x of pts)marks[x]=stamp;
  for(let j=1;j<pts.length;j++)for(let i=0;i<j;i++){const x=pts[i],y=pts[j],t=D[db[x*n+y]];if(t<0)continue;const v=db[t*n+a[x*n+y]];if(marks[v]===stamp)continue;marks[v]=stamp;pts.push(v);if(pts.length>27)throw Error('bare oversize');}
  if(pts.length<minSize)continue;
  let best=null,shift=null;for(const x of pts){const tr=pts.map(y=>db[y*n+x]).sort((a,b)=>a-b);if(!best||earlier(tr,best)){best=tr;shift=x;}}
  const key=best.join('.');if(!indexed.has(key))indexed.set(key,[[db[0*n+shift],db[d*n+shift],db[z*n+shift]],best]);
 }
 const fragments=[...indexed.values()].sort((x,y)=>x[1].length-y[1].length||(earlier(x[1],y[1])?-1:earlier(y[1],x[1])?1:0));
 return {starting_triples:seeds,fragments};
}

if(process.argv[1]&&process.argv[2]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)){
 const spec=JSON.parse(readFileSync(process.argv[2]));const result=generateNativeFragments(spec.catalogue,5);
 const sizes={};for(const [,part]of result.fragments)sizes[part.length]=(sizes[part.length]||0)+1;
 assert.equal(result.starting_triples,238165);assert.deepEqual(sizes,{5:2808,6:576,7:106,8:2,9:36,27:1});
 console.log(JSON.stringify({generated:result.fragments.length,sizes}));
}
