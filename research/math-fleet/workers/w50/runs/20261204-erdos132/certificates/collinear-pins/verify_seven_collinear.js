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
function pinnedLine(S,k){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),frac=(a,b)=>{const g=gcd(a,b);return a/g+"/"+(b/g);};
 const old=new Set();for(const u of S)for(const v of S)if(u>v)old.add((u-v)**2);
 const rs=[...old],D=new Set(rs.map(z=>frac(z,1))),Y=new Map();
 for(const [i,A] of S.entries())for(const B of S.slice(i+1))for(const r of rs)for(const t of rs){
   const d=2*(B-A),n=r-t+B*B-A*A,h=r*d*d-(n-A*d)**2;if(h<0)continue;
   const key=frac(n,d)+":"+frac(h,d*d);if(Y.has(key)||(!h&&S.includes(n/d)))continue;
   const fresh=[...new Set(S.map(c=>frac((n-c*d)**2+h,d*d)).filter(v=>!D.has(v)))].sort();
   if(fresh.length>8-k)continue;Y.set(key,{x:frac(n,d),h:frac(h,d*d),fresh});
 }
 const Y0=[...Y.values()],labels=[...new Set(Y0.flatMap(a=>a.fresh))];let best=0,family=[];
 const each=L=>{const matches=Y0.filter(a=>a.fresh.every(x=>L.includes(x))),n=matches.reduce((s,q)=>s+(q.h==="0/1"?1:2),0);
 if(n>best){best=n;family=[{L,matches}];}else if(n===best)family.push({L,matches});};
 each([]);if(k<8)for(const [i,a] of labels.entries()){each([a]);if(k<7)for(const b of labels.slice(i+1))each([a,b]);}
 return {S,k,possible:Y0,extra:best,family};
}

const assert=require('node:assert/strict');
const shapes=[6,7,8].map(k=>enumerateRulers(7,k));
assert.deepEqual(shapes.map(z=>z.points.length),[1,4,17]);
assert(shapes.every(z=>z.deficient.length===0));
const pads=shapes.flatMap(z=>z.points.map(s=>pinnedLine(s,z.k)));
const noncollinear=pads.filter(z=>z.possible.some(q=>q.h!=="0/1"));
assert.equal(noncollinear.length,1);
const z=noncollinear[0];assert.deepEqual(z.S,[0,1,2,3,4,5,6]);
const logged=z.possible.filter(q=>q.h!=="0/1").map(q=>[q.x,q.h,q.fresh]).sort();
assert.deepEqual(logged,[["5/2","15/4",["10/1","6/1"]],["3/1","16/1",["17/1","20/1"]],["7/2","15/4",["10/1","6/1"]]].sort());
assert(z.possible.filter(q=>q.h==="0/1").every(q=>q.fresh.includes("49/1")));
console.log(JSON.stringify({shapes:shapes.map(v=>({k:v.k,rulers:v.points.length,nodes:v.count.nodes})),possibleOffLine:logged,max:9}));