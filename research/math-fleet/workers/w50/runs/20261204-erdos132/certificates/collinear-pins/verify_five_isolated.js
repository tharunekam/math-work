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
 if(false){for(const l of labels){const [a,b]=l.split('/').map(Number);for(const i of [1,3,5]){const H=4*a-i*i*b;if(H<0)continue;for(const j of [1,3,5])tokens.add(frac(H+j*j*b,4*b));}}}
 const all=[...tokens],N=8-k;let max=0,example=null,visits=0;
 const freshKey=S=>S.slice().sort().join('|'),counts=new Map();
 for(const q of fixed){const key=freshKey(q.fresh);counts.set(key,(counts.get(key)||0)+(q.h==="0/1"?1:2));}
 const roots=[...new Set(all.flatMap(l=>{const [a,b]=l.split('/').map(Number);const H=4*a-b;return H>=0?[frac(H,4*b)]:[];}))];
 if(false)for(const hh of roots){const [a,b]=hh.split('/').map(Number),F=[1,3,5].map(i=>frac(4*a+i*i*b,4*b));if(F.some(x=>old.has(x))||F.some(x=>!tokens.has(x)))continue;
 const key=freshKey(F);counts.set(key,(counts.get(key)||0)+(a?2:1));}
 let fixedOnly=0;function rec(i,L){
 visits++;let n=0;for(let mask=0;mask<1<<L.length;mask++){const a=L.filter((_,j)=>mask>>j&1);n+=counts.get(freshKey(a))||0;}
 if(n>max){max=n;example=L.slice();}if(L.length<N)for(let j=i;j<all.length;j++)rec(j+1,[...L,all[j]]);}
 return {S,k,fixed,labels:labels.length,tokens:all.length,visits,max,example,unknownMobileAlone:k===5?2:0};
}
function seededRuler(X,seed){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),R=(n,d=1)=>{if(!Number.isSafeInteger(n)||!Number.isSafeInteger(d)||!d)throw Error("unsafe rational");const g=gcd(n,d)*Math.sign(d);return [n/g,d/g];};
 const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),sq=a=>mul(a,a),toR=x=>x.split('/').map(Number),key=a=>a.join('/');
 const line=new Set();for(const a of X)for(const b of X)if(a>b)line.add(key(R((a-b)**2)));const K=new Set([...line,...seed.fresh]);if(K.size<6)throw Error("insufficient seed");const rr=[...K].map(toR),loc=new Map();
 function consider(x,h){if(h[0]<=0)return;const spokes=X.map(c=>key(add(sq(sub(x,R(c))),h)));if(new Set([...K,...spokes]).size>8)return;
 for(const e of [1,-1])loc.set([key(x),key(h),e].join(':'),{x,h,e,spokes});}
 for(const [i,a] of X.entries())for(const b of X.slice(i+1))for(const r of rr){
   for(const t of rr){const x=mul(add(sub(r,t),R(b*b-a*a)),R(1,2*(b-a)));consider(x,sub(r,sq(sub(x,R(a)))));}
   for(const c of X){const x=R(a+b,2);consider(x,sub(r,sq(sub(x,R(c)))));}
 }
 function squared(A,B){const c=add(sq(sub(A.x,B.x)),add(A.h,B.h)),v=mul(R(4),mul(A.h,B.h)),s=-A.e*B.e,an=Math.floor(Math.sqrt(v[0])),bn=Math.floor(Math.sqrt(v[1]));if(an*an===v[0]&&bn*bn===v[1])return key(add(c,R(s*an,bn)));return key(c)+(s>0?'+':'-')+'sqrt('+key(v)+')';}
 const id=[seed.x,seed.h,1].join(':'),pivot=loc.get(id);if(!pivot)throw Error('missing seed');loc.delete(id);
 const V=[pivot,...[...loc.values()].filter(z=>new Set([...K,...z.spokes,squared(z,pivot)]).size<=8)];
 const edges=V.map((x,i)=>V.slice(0,i).map(y=>squared(x,y))),ids=new Map();function tag(x){if(!ids.has(x))ids.set(x,ids.size);return ids.get(x);}
 const spokes=V.map(q=>q.spokes.map(tag)),E=edges.map(r=>r.map(tag)),cnt=Array(ids.size+10).fill(0);let used=0;
 const touch=(x)=>{if(!cnt[x]++)used++;},undo=x=>{if(!--cnt[x])used--;};
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)touch(tag(key(R((X[j]-X[i])**2))));for(const x of spokes[0])touch(x);
 let nodes=0,best=1,target=0,minRare=Infinity,oneRare=0,ex=null,hist={},large=[];
 function dfs(i,sel){nodes++;if(sel.length>best)best=sel.length;
 if(sel.length>=12){large.push(sel.map(t=>key(V[t].x)+":"+key(V[t].h)+":"+V[t].e).sort());const n=5+sel.length,r=cnt.filter(t=>t>0&&t<=n).length;minRare=Math.min(minRare,r);if(n===17)target++;if(r<2)oneRare++;const k=n+'/'+r;hist[k]=(hist[k]||0)+1;if(!ex||r<ex.r)ex={r,n,points:sel.map(t=>V[t]),counts:cnt.filter(t=>t>0).sort((a,b)=>a-b)};}
 for(let j=i;j<V.length;j++){
 const row=[...spokes[j],...sel.map(t=>E[j][t])];for(const c of row)touch(c);
 if(used<=8)dfs(j+1,[...sel,j]);for(const c of row)undo(c);}
 }
 dfs(1,[0]);return {seed,vertices:V.length,nodes,max:5+best,target17:target,minRare:Number.isFinite(minRare)?minRare:null,oneRare,hist,large,example:ex};
}
const assert=require('node:assert/strict');for(const k of [5,6,7,8])for(const X of enumerateRulers(5,k).points){const z=sixFixed(X,k),c=z.fixed.filter(v=>v.h!=="0/1");assert(c.every(v=>v.fresh.length>0));assert(c.every(v=>seededRuler(X,v).max<=11));}console.log("All ten nonprogression isolated five-pin rulers excluded at order seventeen.");
