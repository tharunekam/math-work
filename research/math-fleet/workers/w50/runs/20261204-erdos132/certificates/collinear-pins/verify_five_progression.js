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
function seededFiveAP(seed){
 const X=[0,1,2,3,4],gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),R=(n,d=1)=>{if(!Number.isSafeInteger(n)||!Number.isSafeInteger(d)||!d)throw Error("unsafe rational");const g=gcd(n,d)*Math.sign(d);return [n/g,d/g];};
 const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),sq=a=>mul(a,a),toR=x=>x.split('/').map(Number),key=a=>a.join('/');
 const K=new Set(['1/1','4/1','9/1','16/1',...seed.fresh]),rr=[...K].map(toR),loc=new Map();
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
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)touch(tag(key(R((j-i)**2))));for(const x of spokes[0])touch(x);
 let nodes=0,best=1,target=0,minRare=Infinity,oneRare=0,ex=null,hist={},large=[];
 function dfs(i,sel){nodes++;if(sel.length>best)best=sel.length;
 if(sel.length>=12){large.push(sel.map(t=>key(V[t].x)+":"+key(V[t].h)+":"+V[t].e).sort());const n=5+sel.length,r=cnt.filter(t=>t>0&&t<=n).length;minRare=Math.min(minRare,r);if(n===17)target++;if(r<2)oneRare++;const k=n+'/'+r;hist[k]=(hist[k]||0)+1;if(!ex||r<ex.r)ex={r,n,points:sel.map(t=>V[t]),counts:cnt.filter(t=>t>0).sort((a,b)=>a-b)};}
 for(let j=i;j<V.length;j++){
 const row=[...spokes[j],...sel.map(t=>E[j][t])];for(const c of row)touch(c);
 if(used<=8)dfs(j+1,[...sel,j]);for(const c of row)undo(c);}
 }
 dfs(1,[0]);return {seed,vertices:V.length,nodes,max:5+best,target17:target,minRare:Number.isFinite(minRare)?minRare:null,oneRare,hist,large,example:ex};
}
function fiveAPFamily(spec){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),R=(n,d=1)=>{if(!Number.isSafeInteger(n)||!Number.isSafeInteger(d)||!d)throw Error("unsafe rational");const g=gcd(n,d)*Math.sign(d);return [n/g,d/g];};
 const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),sqr=a=>mul(a,a),key=a=>a.join('/'),tag=(a,b)=>4*a+':'+4*b;
 const src=[[1,0],[4,0],[9,0],[16,0]],X=[0,1,2,3,4];
 const cols=spec.kind==='circle'?X.filter(i=>i!==spec.c).map(i=>[spec.r+i*i-spec.c**2,-2*(i-spec.c)]):[...new Set(X.map(i=>(i-spec.c)**2))].map(c=>[c,1]);if(cols.length!==4)throw Error('not four fresh');
 const L=[...src,...cols],tokens=new Set(L.map(([a,b])=>tag(a,b))),root=new Map(),generic=[];
 for(const [i,A] of L.entries())for(const [j,B] of L.entries()){const v=X.map(k=>[(1-k)*A[0]+k*B[0]+k*(k-1),(1-k)*A[1]+k*B[1]]);
 if(v.every(w=>tokens.has(tag(...w)))){generic.push([i,j]);continue;}
 for(const [a,b] of v)if(!tokens.has(tag(a,b)))for(const [c,d] of L)if(b!==d){const t=R(4*(a-c),4*(d-b));root.set(key(t),t);}
 }
 function inst(t){
 const lens=L.map(([a,b])=>mul(R(1,4),add(R(4*a),mul(R(4*b),t)))),K=new Set(lens.map(key));
 if(K.size!==8||lens.some(v=>v[0]<=0))return null;
 const V=[];for(const A of lens)for(const B of lens){
 const x=mul(R(1,2),add(R(1),sub(A,B))),h=sub(A,sqr(x));if(h[0]<=0)continue;
 const s=X.map(i=>key(add(sqr(sub(x,R(i))),h)));if(s.every(x=>K.has(x)))for(const e of [1,-1])V.push({x,h,e,s});}
 if(V.length<12)return {V:V.length};
 function dist(A,B){const c=add(sqr(sub(A.x,B.x)),add(A.h,B.h)),v=mul(R(4),mul(A.h,B.h)),p=Math.floor(Math.sqrt(v[0])),q=Math.floor(Math.sqrt(v[1]));return p*p===v[0]&&q*q===v[1]?key(add(c,R(-A.e*B.e*p,q))):null;}
 const E=V.map((x,i)=>V.slice(0,i).map(y=>dist(x,y))),hist={},counts=new Map([...K].map(v=>[v,0]));const bump=(a,n)=>a.forEach(x=>counts.set(x,counts.get(x)+n));
 for(const [i,x] of X.entries())for(const y of X.slice(i+1))bump([key(R((y-x)**2))],1);
 let best=0;function clique(sel,opt){best=Math.max(best,sel.length);if(sel.length>=12){const n=sel.length+5,r=[...counts.values()].filter(v=>v>0&&v<=n).length;const k=n+'/'+r;hist[k]=(hist[k]||0)+1;}
 for(let i=0;i<opt.length;i++){if(sel.length+opt.length-i<12)break;const j=opt[i],s=[...V[j].s,...sel.map(t=>E[j][t])];bump(s,1);clique([...sel,j],opt.slice(i+1).filter(t=>K.has(E[t][j])));bump(s,-1);}}
 clique([],V.map((_,i)=>i));return {V:V.length,best,hist};
 }
 const rows=[];for(const t of root.values()){const v=inst(t);if(v)rows.push({t,...v});}
 return {spec,generic,rootCount:root.size,valid:rows.length,ge12:rows.filter(x=>x.V>=12),maxCandidate:Math.max(0,...rows.map(z=>z.V))};
}
const assert=require('node:assert/strict');
const seed=sixFixed([0,1,2,3,4],4).fixed.filter(z=>z.h!=='0/1'&&Number(z.x.split('/')[0])/Number(z.x.split('/')[1])<=2);
assert.equal(seed.length,56);assert(seed.every(z=>z.fresh.length>=2));
const rr=seed.map(seededFiveAP);
assert(rr.every(z=>z.minRare===null||z.minRare===4));assert(rr.every(z=>z.oneRare===0));assert.equal(Math.max(...rr.map(z=>z.max)),19);
const all=new Map();for(const row of rr)for(const shape of row.large)for(const hx of [0,1])for(const hy of [-1,1]){const v=shape.map(t=>{const [x,h,e]=t.split(':'),[a,b]=x.split('/').map(Number);return (hx?(4*b-a)+'/'+b:x)+':'+h+':'+hy*Number(e);}).sort();all.set(v.join('|'),v);}
const sites=[...all.values()],sizes=[12,13,14].map(n=>sites.filter(s=>s.length===n).length);assert.deepEqual(sizes,[117,16,1]);
const maximal=sites.filter(s=>!sites.some(t=>t.length>s.length&&s.every(x=>t.includes(x))));assert.deepEqual(maximal.map(z=>z.length+5).sort(),[18,18,19]);
const specs=[];for(let c=0;c<=2;c++)for(const r of [1,4,9,16])specs.push({kind:'circle',c,r});for(const c of [0.5,1])specs.push({kind:'line',c});
const moving=specs.map(fiveAPFamily);assert(moving.every(z=>z.generic.length<=4&&z.ge12.every(x=>!Object.keys(x.hist).length)));console.log(JSON.stringify({seeds:seed.length,distinct:sizes,maximal:maximal.map(s=>s.length+5),exceptionalTests:moving.reduce((a,z)=>a+z.rootCount,0)}));
