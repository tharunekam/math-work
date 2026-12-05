import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

function automorphismOrbits(rows) {
 const n=rows.length,V=rows.map((_,i)=>i),bit=(r,i)=>r>>i&1,degree=rows.map(r=>V.filter(j=>bit(r,j)).length);
 const perm=Array(n).fill(-1),autos=[];function extend(used,assigned) {
  if(assigned.length===n){autos.push([...perm]);return}
  let best=null,choices=[];
  for(const i of V)if(perm[i]===-1){
   const c=V.filter(v=>!bit(used,v)&&degree[i]===degree[v]&&assigned.every(k=>bit(rows[i],k)===bit(rows[v],perm[k])));
   if(best===null||c.length<choices.length){best=i;choices=c;if(!c.length)break}
  }
  for(const v of choices){perm[best]=v;extend(used|(1<<v),assigned.concat(best));perm[best]=-1}
 }
 extend(0,[]);const out=[],touched=new Set();for(const i of V)if(!touched.has(i)){const o=[...new Set(autos.map(p=>p[i]))].sort((a,b)=>a-b);o.forEach(v=>touched.add(v));out.push(o)}
 if(JSON.stringify(out)!==JSON.stringify([[0,3,11,12],[1,2,7,10],[4],[5,6,8,9]])||autos.length!==8)throw Error('Original automorphism orbits');
 return {count:autos.length,orbits:out};
}

function checkInvariantTetra(rows, proof) {
 const type=[0,1,1,0,2,3,3,1,3,3,1,0,0],mult=[4n,4n,1n,4n],V=rows.map((_,i)=>i);
 const sum=a=>a.reduce((u,v)=>u+v,0n),abs=x=>x<0n?-x:x;
 const bit=(m,i)=>m>>i&1,edges=V.flatMap(i=>V.filter(j=>j>i&&bit(rows[i],j)).map(j=>[i,j]));
 function fail(message){throw Error(message)}
 function half(w,D,F,p){
   if(F<0||F>=8192||p<0||p>=13||bit(F,p))fail('selector coordinates');
   const x=V.map(i=>bit(F,i)?2n*w[type[i]]:0n);x[p]=D-sum(x);
   if(x[p]<0n||x[p]>2n*w[type[p]])fail('infeasible selector');return x;
 }
 const energy=x=>sum(edges.map(([i,j])=>x[i]*x[j]));
 const pair=(x,y)=>sum(edges.map(([i,j])=>x[i]*y[j]+x[j]*y[i]));
 function checkFormula(F,p,counts,poly,nei) {
   const full=V.filter(i=>bit(F,i)),found=[0,0,0,0],neighbors=[0,0,0,0],edgesByClass=Array(10).fill(0);
   for(const i of full){found[type[i]]++;if(bit(rows[p],i))neighbors[type[i]]++}
   for(const [i,j] of edges)if(bit(F,i)&&bit(F,j)){let v=Math.max(type[i],type[j]),u=Math.min(type[i],type[j]);edgesByClass[v*(v+1)/2+u]++}
   if([found,neighbors,edgesByClass].some((r,k)=>r.some((a,i)=>a!==[counts,nei,poly][k][i])))fail('analytical pair polynomial');
 }
 checkFormula(368,9,[0,0,1,3],[0,0,0,0,0,0,0,0,0,1],[0,0,0,1]);
 checkFormula(428,10,[1,2,0,2],[0,0,0,0,0,0,0,1,0,0],[0,0,0,1]);
 const basis=[[1n,0n,0n,0n],[0n,1n,0n,0n],[0n,0n,4n,0n],[0n,0n,0n,1n]];
 const counts={S:0,A:0,I:0,P:0,T:0};let pos=0,maxDepth=0,polarized=0;
 function visit(v,D,depth) {
   if(!v.every(w=>w.every(t=>t>=0n)&&sum(w.map((t,i)=>t*mult[i]))===D))fail('normalized simplex');
   if(pos>=proof.length)fail('truncated traversal');
   const [op,...args]=proof[pos++];if(!Object.hasOwn(counts,op))fail('unknown decision');
   counts[op]++;maxDepth=Math.max(maxDepth,depth);
   if(op==='S'){
     const [i,j]=args;if(!(0<=i&&i<j&&j<4))fail('invalid edge');
     const mid=v[i].map((x,k)=>x+v[j][k]),t=v.map(w=>w.map(x=>2n*x)),a=[...t],b=[...t];a[i]=mid;b[j]=mid;
     visit(a,2n*D,depth+1);visit(b,2n*D,depth+1);return;
   }
   if(op==='I'){
     const F=args[0];if(F<0||F>=8192||V.some(i=>bit(F,i)&&(F&rows[i])))fail('not independent');
     if(v.some(w=>2n*sum(V.filter(i=>bit(F,i)).map(i=>w[type[i]]))<D))fail('independent mass');return;
   }
   if(op==='A'){for(const w of v){half(w,D,368,9);half(w,D,428,10)}return}
   if(op==='P'){
     const x=v.map(w=>half(w,D,args[0],args[1]));for(let i=0;i<4;i++)for(let j=0;j<=i;j++){
       polarized++;if(20n*pair(x[i],x[j])>=3n*D*D)fail('strict mixed coefficient');
     }return;
   }
   const w=v[0].map((_,i)=>sum(v.map(k=>k[i]))),Z=8n*D,x=half(w,4n*D,args[0],args[1]);
   const diffs=v.map(k=>sum(k.map((a,i)=>mult[i]*abs(4n*a-w[i])))),rad=diffs.reduce((a,b)=>a>b?a:b);
   if(160n*(energy(x)+rad*(Z/2n))>=3n*Z*Z)fail('strict transfer bound');
 }
 visit(basis,4n,0);
 if(pos!==proof.length||counts.S+1!==counts.A+counts.I+counts.P+counts.T)fail('trailing traversal or non-binary tree');
 return {originalEdges:edges.length,verifiedNodes:pos,maxDepth,counts,vertexAndMixedStrictTests:polarized};
}

function makeAscentSegments(data) {
 const q=data.center_numerators,n=q.length,R=q.map((_,i)=>i),ea=data.edges
 const g=(a,b)=>b?g(b,a%b):a
 const rat=(num,den)=>{if(den<0){num=-num;den=-den}const d=g(Math.abs(num),den);return [num/d,den/d]}
 const lt=(x,y)=>x[0]*y[1]<y[0]*x[1]
 const lhs=q.map(x=>2*x),slope=[-2,1,1,-2,4,0,0,1,0,0,1,-2,-2]
 const out=[]
 function interval(b0,b1,iv){if(b1===0)return b0>=0;if(b1>0){const lo=rat(-b0,b1);if(lt(iv[0],lo))iv[0]=lo}else{const hi=rat(-b0,b1);if(lt(hi,iv[1]))iv[1]=hi}return !lt(iv[1],iv[0])}
 for(const p of R)for(let mask=0;mask<8192;mask++) if(!(mask>>p&1)){
   const s=R.map(i=>mask>>i&1?lhs[i]:0),d=R.map(i=>mask>>i&1?slope[i]:0)
   s[p]=35-s.reduce((a,b)=>a+b,0);d[p]=-d.reduce((a,b)=>a+b,0)
   const iv=[[0,1],[1,1]]
   if(!interval(s[p],d[p],iv)||!interval(lhs[p]-s[p],slope[p]-d[p],iv))continue
   const poly=ea.reduce(([a,b,c],[i,j])=>[a+s[i]*s[j],b+s[i]*d[j]+s[j]*d[i],c+d[i]*d[j]],[0,0,0])
   out.push({p,mask,iv,poly})
 }
 return out
}



function makePlateauSegments(data) {
 const q=data.center_numerators,n=q.length,R=q.map((_,i)=>i),ea=data.edges
 const g=(a,b)=>b?g(b,a%b):a
 const rat=(num,den)=>{if(den<0){num=-num;den=-den}const d=g(Math.abs(num),den);return [num/d,den/d]}
 const lt=(x,y)=>x[0]*y[1]<y[0]*x[1]
 const type=[0,1,1,0,2,3,3,1,3,3,1,0,0],lhs=type.map(i=>[0,4,4,5][i]),slope=type.map(i=>[4,-4,0,0][i])
 const out=[]
 function interval(b0,b1,iv){if(b1===0)return b0>=0;if(b1>0){const lo=rat(-b0,b1);if(lt(iv[0],lo))iv[0]=lo}else{const hi=rat(-b0,b1);if(lt(hi,iv[1]))iv[1]=hi}return !lt(iv[1],iv[0])}
 for(const p of R)for(let mask=0;mask<8192;mask++) if(!(mask>>p&1)){
   const s=R.map(i=>mask>>i&1?lhs[i]:0),d=R.map(i=>mask>>i&1?slope[i]:0)
   s[p]=20-s.reduce((a,b)=>a+b,0);d[p]=-d.reduce((a,b)=>a+b,0)
   const iv=[[0,1],[1,1]]
   if(!interval(s[p],d[p],iv)||!interval(lhs[p]-s[p],slope[p]-d[p],iv))continue
   const poly=ea.reduce(([a,b,c],[i,j])=>[a+s[i]*s[j],b+s[i]*d[j]+s[j]*d[i],c+d[i]*d[j]],[0,0,0])
   out.push({p,mask,iv,poly})
 }
 return out
}



function auditAscentPlateau(data, policies, which) {
 const rat=(a,b=1)=>[BigInt(a),0n,BigInt(b)], theta=[-5n,1n,4n];
 const sign=x=>x<0n?-1:x>0n?1:0;
 function sgn(a,b) {if(!a||!b||sign(a)===sign(b))return sign(a||b);const d=a*a-29n*b*b;return sign(a)*sign(d)}
 const compare=(x,y)=>sgn(x[0]*y[2]-y[0]*x[2],x[1]*y[2]-y[1]*x[2]);
 const at=(p,x)=>{
   const [a,b,d]=x,[r,s,t]=p.map(BigInt);
   return sgn(r*d*d+s*a*d+t*(a*a+29n*b*b),s*b*d+2n*t*a*b);
 };
 const quarter=rat(1,4),half=rat(1,2),one=rat(1),zero=rat(0);
 const pieces=which==='plateau'?[
   {p:1,f:3396,lo:zero,hi:theta,poly:[30,0,0]},
   {p:1,f:3417,lo:theta,hi:quarter,poly:[34,-40,-16]},
   {p:0,f:3416,lo:quarter,hi:half,poly:[26,-8,-16]},
   {p:0,f:3408,lo:half,hi:one,poly:[26,-16,0]}
 ]:[
   {p:1,f:3396,lo:zero,hi:rat(2,5),poly:[88,8,0]},
   {p:5,f:848,lo:rat(2,5),hi:one,poly:[104,-32,0]}
 ];
 let comparisons=0,diagonal=0,interior=0,ties=0;
 for(const part of pieces){
  const source=policies.find(k=>k.p===part.p&&k.mask===part.f);
  if(!source||source.poly.some((c,i)=>c!==part.poly[i])||compare(rat(...source.iv[0]),part.lo)>0||compare(rat(...source.iv[1]),part.hi)<0)throw Error('minimizer failed');
  for(const k of policies){
   const left=rat(...k.iv[0]),right=rat(...k.iv[1]),lo=compare(left,part.lo)<0?part.lo:left,hi=compare(right,part.hi)>0?part.hi:right;
   const order=compare(lo,hi);if(order>0)continue;comparisons++;if(!order)diagonal++;
   const diff=k.poly.map((x,i)=>x-part.poly[i]);
   if(at(diff,lo)<0||at(diff,hi)<0)throw Error('endpoint violation');
   if(diff.every(c=>c===0))ties++;
   if(diff[2]>0){const v=rat(-diff[1],2*diff[2]);if(compare(lo,v)<0&&compare(v,hi)<0){
    interior++;if(4n*BigInt(diff[0])*BigInt(diff[2])<BigInt(diff[1])**2n)throw Error('interior violation');
   }}
  }
 }
 return {path:which,originalPolicies:53248,feasibleDomains:policies.length,distinctPolynomials:new Set(policies.map(k=>k.poly.join(','))).size,comparisons,singletonComparisons:diagonal,interiorVertexChecks:interior,identicalPolynomialComparisons:ties,
 pieces:pieces.map(p=>({pivot:p.p,full:p.f,low:p.lo.map(Number),high:p.hi.map(Number),polynomial:p.poly}))};
}

const read=name=>readFileSync(new URL(name,import.meta.url),'utf8');
const sha=s=>createHash('sha256').update(s).digest('hex');
const guard=read('../../c00-sharpness/C00PrimitiveGuard.lean'),trace=read('subdivision.json');
if(sha(guard)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b'||sha(trace)!=='29c1802d37dce14741e3fffefb8d62a832fd74b65dbceda581fed6efa7e4b45c')throw Error('original graph or partition mismatch');
const rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| \d+ => (\d+)/g)].map(m=>Number(m[1]));
const data={rows,edges:rows.flatMap((r,i)=>rows.flatMap((_,j)=>i<j&&(r>>j&1)?[[i,j]]:[])),center_numerators:[1,3,3,1,3,4,4,3,4,4,3,1,1]};
const automorphisms=automorphismOrbits(rows),tetrahedra=checkInvariantTetra(rows,JSON.parse(trace));
const pathChecks=[auditAscentPlateau(data,makeAscentSegments(data),'ascent'),auditAscentPlateau(data,makePlateauSegments(data),'plateau')];
const result={originalGuardSha256:sha(guard),automorphisms,tetrahedra,pathChecks,sharpMaximum:'3/160',sharpGapBelowOneFiftieth:'1/800',parameterOfLastEquality:'(sqrt(29)-5)/4',subdivisionSha256:sha(trace)};
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read('verdict.json'))))throw Error('computed verdict differs');
console.log(JSON.stringify(result,null,2));
