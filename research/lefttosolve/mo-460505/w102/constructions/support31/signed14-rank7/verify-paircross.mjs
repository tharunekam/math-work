import fs from 'node:fs';
import assert from 'node:assert/strict';
const graph=JSON.parse(fs.readFileSync('graph14-4.json','utf8'));
const F=['1112121','1112212','1121112','1121221','1211111','1211222','1222122','1222211'].map(s=>[...s].map(Number));
const a=[1,2,1,2,2,1,2,1];
const mod=x=>(x%3+3)%3;
const norm=v=>{let x=v.map(mod);let k=x.find(t=>t!==0)||0;return x.map(t=>mod(k*t)).join('')};
const image=v=>norm(F.map((f,i)=>a[i]*f.reduce((s,x,j)=>s+x*v[j],0)));
const R=[...Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>+(i===j))),...graph[3][1]].map(image), RS=new Set(R);
function* comb(arr,k,i=0,p=[]){if(k===0){yield p;return;}for(let j=i;j<=arr.length-k;j++)yield*comb(arr,k-1,j+1,[...p,arr[j]])}
const add=(p,q,k)=>norm([...p].map((x,i)=>+x+k*+q[i]));
const sec=(p,q)=>[add(p,q,1),add(p,q,-1)];
const E=new Map();let eidx=0;for(const [p,q] of comb(R,2)){for(const v of sec(p,q)){assert(!E.has(v)&&!RS.has(v));E.set(v,eidx)}eidx++}assert.equal(E.size,182);
const roots=[...comb([0,1,2,3,4,5,6,7],2)].map(([i,j])=>norm(Array.from({length:8},(_,k)=>+(k===i)-+(k===j))));const rootset=new Set(roots);
// Independent plane generation: span triples of roots, with no block-partition input.
const Umap=new Map();for(const [p,q,r] of comb(roots,3)){
 const U=new Set();for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++)if(i||j||k){const v=norm([...p].map((x,l)=>i*+x+j*+q[l]+k*+r[l]));if(v!=='00000000')U.add(v)}
 if(U.size!==13)continue;const S=[...U].sort();Umap.set(S.join('/'),S);
}assert.equal(Umap.size,1050);
const data=[];let graphChecks=0,maxComponent=0;
for(const U of Umap.values()){
 const eligible=U.filter(p=>!RS.has(p)&&!E.has(p));
 const n=U.filter(p=>rootset.has(p)).length;
 const free=Array.from({length:8},(_,i)=>U.every(p=>p[i]==='0')).filter(Boolean).length;
 const missing=new Set(U.filter(p=>E.has(p)).map(p=>E.get(p)));
 for(const Q of comb(eligible,4)){
  if([...comb(Q,3)].some(([p,q,r])=>sec(p,q).includes(r)))continue;
  // Direct cross-secant comparisons, independent of the Python opposite-pair labels.
  const S=Q.flatMap(q=>R.map(r=>sec(q,r)));const adjacency=Array.from({length:56},()=>[]);
  for(let i=0;i<56;i++)for(let j=i+1;j<56;j++)if(Math.floor(i/14)!==Math.floor(j/14)){
   graphChecks++;if(S[i].some(p=>S[j].includes(p))){adjacency[i].push(j);adjacency[j].push(i)}
  }
  // Exhaust all subsets on each connected component; the cover number is additive.
  const seen=new Set();let c=0;
  for(let i=0;i<56;i++)if(adjacency[i].length&&!seen.has(i)){
   const C=[i];seen.add(i);for(let j=0;j<C.length;j++)for(const t of adjacency[C[j]])if(!seen.has(t)){seen.add(t);C.push(t)}
   maxComponent=Math.max(maxComponent,C.length);assert(C.length<=20);
   const map=new Map(C.map((p,j)=>[p,j]));const edges=[];
   for(let j=0;j<C.length;j++)for(const t of adjacency[C[j]])if(j<map.get(t))edges.push((1<<j)|(1<<map.get(t)));
   let min=C.length;for(let m=0;m<(1<<C.length);m++)if(edges.every(e=>m&e)){
    let h=m,k=0;while(h){h&=h-1;k++}min=Math.min(min,k);
   }c+=min;
  }
  data.push({Q,U,missing,free,n,c});
 }
}
data.sort((p,q)=>p.Q.join('/').localeCompare(q.Q.join('/')));assert.equal(data.length,7294);assert.equal(new Set(data.map(d=>d.Q.join('/'))).size,7294);
const expected=JSON.parse(fs.readFileSync('paircross-excluded.json','utf8'));assert.deepEqual(data.map(d=>d.Q),expected.qs.map(Q=>Q.map(v=>v.join(''))));
const found=[];let checked=0,coarse=0;
// Check the entire unordered domain; the bound filters only cases incapable of exceeding 49.
for(let i=0;i<data.length;i++)for(let j=0;j<i;j++){
 const p=data[i],q=data[j];if(p.c+q.c<37||p.free+q.free>5)continue;coarse++;
 if(p.U.some(v=>q.U.includes(v)))continue;
 const m=new Set([...p.missing,...q.missing]).size,b=m+p.c+q.c;if(m>13||b<=49)continue;checked++;
 if(p.Q.some(v=>q.Q.some(w=>sec(v,w).some(z=>RS.has(z)))))continue;
 found.push([i,j,m,b]);
}
assert.deepEqual(found,expected.excluded);assert.equal(found.length,2520);assert.equal(checked,7308);
console.log('PLANES',Umap.size,'QUADRANGLES',data.length,'CROSS COMPARISONS',graphChecks,'MAX COMPONENT',maxComponent);
console.log('COARSE',coarse,'PRE-CAP',checked,'EXCLUDED',found.length,'BOUND',new Set(found.map(r=>r[3])));
