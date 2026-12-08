function enumerateRulers(m,k){
const count={nodes:0,single:0,rankDeficient:0,infeasible:0},points=new Map(),deficient=[],gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),prim=a=>{const g=a.reduce(gcd,0);return g?a.map(x=>x/g):a;};
const cases=(n,z)=>{const rr=[];function gen(v,i){if(v.length===z){rr.push(v);return}for(let t=i;t<=n-(z-v.length)+1;t++)gen([...v,t],t+1);}gen([],1);return rr;};
const choices=Array.from({length:m},(_,i)=>cases(k-1,i));
const row=(b,a,c)=>Array.from({length:k},(_,i)=>+(i<b)-(i<a)-(i<c));
function insert(B,v){
 v=v.slice();for(let p=0;p<k;p++)if(B[p]&&v[p]){const a=B[p][p],b=v[p],g=gcd(a,b);v=prim(v.map((x,j)=>(a/g)*x-(b/g)*B[p][j]));}
 const col=v.findIndex(Boolean);if(col<0)return B;
 if(v.every(x=>x>=0)||v.every(x=>x<=0))return null;
 let C=B.slice();C[col]=v;for(let p=0;p<k;p++)if(p!==col&&C[p]&&C[p][col]){
 const a=v[col],b=C[p][col],g=gcd(a,b),w=prim(C[p].map((x,j)=>(a/g)*x-(b/g)*v[j]));
 if(w.every(x=>x>=0)||w.every(x=>x<=0))return null;C[p]=w;}
 return C;
}
function compute(B,x,i,used){
 count.nodes++;const empty=[];for(let j=0;j<k;j++)if(!B[j])empty.push(j);
 if(empty.length===1){count.single++;const f=empty[0],den=B.reduce((d,r,p)=>r?d/gcd(d,r[p])*Math.abs(r[p]):d,1),gaps=B.map((r,p)=>r?-r[f]*(den/r[p]):den);if(gaps.some(x=>x<=0))return;
 let sum=0;const lens=[0,...gaps.map(v=>sum+=v)],sites=x.map(t=>lens[t]),D=new Set();
 for(const [j,y] of sites.entries())for(const z of sites.slice(j+1))D.add(z-y);
 if(D.size!==k||[...D].some(d=>!lens.includes(d)))return;
 const norm=prim(sites),rev=norm.slice().reverse().map(a=>norm.at(-1)-a);
 const key=[norm.join(','),rev.join(',')].sort()[0];points.set(key,key.split(',').map(Number));return;}
 if(i===m-1){if(used===(1<<k)-1){count.rankDeficient++;deficient.push({x,B});}return}
 for(const rr of choices[m-i-1]){
 let C=B,mask=used;
 for(let j=i+1;j<m;j++){const c=rr[j-i-1];if(c>=x[j]){C=null;break;}C=insert(C,row(x[j],x[i],c));if(!C)break;mask|=1<<(c-1);}
 if(C)compute(C,x,i+1,mask);else count.infeasible++;
 }
}
for(const middle of choices[m-2]){
 const x=[0,...middle,k],u=x.slice(1).reduce((s,v)=>s|(1<<(v-1)),0);compute(Array(k).fill(null),x,1,u);}
return {m,k,count,points:[...points.values()],deficient};}
function sixFixed(S,k){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),frac=(a,b)=>{const g=gcd(a,b);return a/g+"/"+(b/g);};
 let dists=new Set();for(const a of S)for(const b of S)if(a>b)dists.add((a-b)**2);
 const rr=[...dists],old=new Set(rr.map(z=>frac(z,1))),opts=new Map();
 function add(n,d,h){
   if(h<0||(!h&&S.includes(n/d)))return;const key=frac(n,d)+":"+frac(h,d*d);if(opts.has(key))return;
   const spokes=S.map(s=>frac((n-s*d)**2+h,d*d)),fresh=[...new Set(spokes.filter(v=>!old.has(v)))].sort();
   if(fresh.length>8-k||fresh.length===new Set(spokes).size)return;opts.set(key,{x:frac(n,d),h:frac(h,d*d),fresh});}
 for(const [i,a] of S.entries())for(const b of S.slice(i+1))for(const r of rr){
   for(const s of rr){const d=2*(b-a),n=r-s+b*b-a*a;add(n,d,r*d*d-(n-a*d)**2);}
   for(const c of S){const n=a+b,d=2;add(n,d,r*d*d-(n-c*d)**2);}
 }
 const fixed=[...opts.values()],labels=[...new Set(fixed.flatMap(z=>z.fresh))];
 const val=z=>Number(z.split('/')[0])/Number(z.split('/')[1]);
 const tokens=new Set(labels);
 if(k===5){for(const l of labels){const [a,b]=l.split('/').map(Number);for(const i of [1,3,5]){const H=4*a-i*i*b;if(H<0)continue;for(const j of [1,3,5])tokens.add(frac(H+j*j*b,4*b));}}}
 const all=[...tokens],N=8-k;let max=0,example=null,visits=0;
 const freshKey=S=>S.slice().sort().join('|'),counts=new Map();
 for(const q of fixed){const key=freshKey(q.fresh);counts.set(key,(counts.get(key)||0)+(q.h==="0/1"?1:2));}
 const roots=[...new Set(all.flatMap(l=>{const [a,b]=l.split('/').map(Number);const H=4*a-b;return H>=0?[frac(H,4*b)]:[];}))];
 if(k===5)for(const hh of roots){const [a,b]=hh.split('/').map(Number),F=[1,3,5].map(i=>frac(4*a+i*i*b,4*b));if(F.some(x=>old.has(x))||F.some(x=>!tokens.has(x)))continue;
 const key=freshKey(F);counts.set(key,(counts.get(key)||0)+(a?2:1));}
 let fixedOnly=0;function rec(i,L){
 visits++;let n=0;for(let mask=0;mask<1<<L.length;mask++){const a=L.filter((_,j)=>mask>>j&1);n+=counts.get(freshKey(a))||0;}
 if(n>max){max=n;example=L.slice();}if(L.length<N)for(let j=i;j<all.length;j++)rec(j+1,[...L,all[j]]);}
 rec(0,[]);return {S,k,fixed,labels:labels.length,tokens:all.length,visits,max,example,unknownMobileAlone:k===5?2:0};
}
function shearCharts(R){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),lcm=(a,b)=>a/gcd(a,b)*Math.abs(b);
 const fam={};for(const row of R)for(const {B,x} of row.deficient){
   const f=[];for(let i=0;i<row.k;i++)if(!B[i])f.push(i);
   if(f.length!==2)throw Error("dimension");
   const d=B.reduce((a,r,i)=>r?lcm(a,r[i]):a,1);
   let v=[0,0];const lens=[v];for(let j=0;j<row.k;j++){v=f.map((c,k)=>v[k]+(B[j]?-B[j][c]*(d/B[j][j]):(j===c?d:0)));lens.push(v);}
   const S=x.map(i=>lens[i]);let best=null,P;
   for(const A of S)for(const B of S)for(const C of S){
     const dx=B[0]-A[0],dy=B[1]-A[1],ex=C[0]-A[0],ey=C[1]-A[1],D=dx*ey-ex*dy;if(!D)continue;
     let V=S.map(([x,y])=>[(x-A[0])*ey-(y-A[1])*ex,dx*(y-A[1])-dy*(x-A[0])]);if(D<0)V=V.map(([u,v])=>[-u,-v]);const g=V.flat().reduce(gcd,Math.abs(D));V=V.map(z=>z.map(t=>t/g)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const key=JSON.stringify(V);
     if(best===null||key<best){best=key;P=V;}}
   if(!best)throw Error("affine dimension");
   if(fam[best]){fam[best].leaves++;fam[best].from.push(row.k);}else fam[best]={k:row.k,P,leaves:1,from:[row.k]};}
 return Object.values(fam);
}
const assert=require('node:assert/strict');const rows=[5,6,7,8].map(k=>enumerateRulers(6,k));const families=shearCharts(rows);assert.equal(families.length,4);const isolated=rows.map(z=>z.points.map(s=>sixFixed(s,z.k)));assert.deepEqual(isolated.map(a=>Math.max(...a.map(q=>q.max))),[10,5,4,3]);console.log(JSON.stringify({rulers:rows.map(q=>q.points.length),families:families.map(z=>z.P),maxima:isolated.map(a=>Math.max(...a.map(q=>q.max)))}));
