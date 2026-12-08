function projectionSites(model){
 const m=model.P.length;
 const check=(a)=>{if(a.some(x=>!Number.isSafeInteger(x)))throw Error("unsafe poly");return a;};const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),trim=a=>{let k=a.length;while(k&&a[k-1]===0)k--;return check(a.slice(0,k));},scale=(a,k)=>trim(a.map(t=>t*k)),sub=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)-(b[i]||0))),add=(a,b)=>sub(a,scale(b,-1)),mul=(a,b)=>{const c=Array(a.length+b.length).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c);},sq=a=>mul(a,a),prim=a=>{a=trim(a);if(!a.length)return a;const g=a.reduce(gcd,0)*Math.sign(a.at(-1));return a.map(x=>x/g);},rem=(a,b)=>{a=prim(a);while(a.length>=b.length&&a.length){const d=a.length-b.length,z=a.at(-1),w=b.at(-1);a=prim(sub(scale(a,w),[...Array(d).fill(0),...scale(b,z)]));}return a;};
 const divs=n=>{n=Math.abs(n);let r=[];for(let d=1;d*d<=n;d++)if(n%d===0){r.push(d);if(d*d!==n)r.push(n/d);}return r;};
 const factorMemo=new Map();function factors(v){v=prim(v);const k=v.join(',');if(factorMemo.has(k))return factorMemo.get(k);let out=[];
 if(v.length>=2){let rt=null;if(v.length===2)out=[v];else{
 if(!v[0])rt=[0,1];else search:for(const den of divs(v.at(-1)))for(const num of divs(v[0]))for(const s of [-1,1]){if(gcd(num,den)!==1)continue;const n=s*num;let z=0;for(let j=0;j<v.length;j++)z+=v[j]*n**j*den**(v.length-1-j);if(z===0){rt=[-n,den];break search;}}
 if(!rt)out=[v];else{let a=v.slice(),q=[];for(let j=v.length-1;j>0;j--){const g=a[j]/rt[1];if(!Number.isSafeInteger(g))throw Error('inexact division');q[j-1]=g;a[j-1]-=g*rt[0];}if(a[0])throw Error('bad quotient');out=[rt,...factors(q)];}}}
 const keys=[...new Set(out.map(x=>x.join(',')))];factorMemo.set(k,keys.map(x=>x.split(',').map(Number)));return factorMemo.get(k);}
 const k=model.k,S=model.P.map(trim),L=model.old.map(sq),byRoot=new Map(),generic=[];
 for(let A=0;A<m;A++)for(let B=A+1;B<m;B++){
 if(k===8&&(A!==0||B!==1))continue;
 const d=scale(sub(S[B],S[A]),2),dx=S.map(x=>sub(x,S[A])),c=S.map(x=>sub(sq(x),sq(S[A])));
 for(let r=0;r<k;r++)for(let t=0;t<k;t++){
 const n=add(sub(L[r],L[t]),c[B]),h=sub(mul(L[r],sq(d)),sq(sub(n,mul(d,S[A]))));
 if(!h.length)continue;
 const targets=S.map((x,i)=>L.map(l=>sub(mul(d,sub(add(L[r],c[i]),l)),scale(mul(n,dx[i]),2))));
 const genericOld=targets.map(row=>row.some(v=>!v.length));
 const desc={A,B,r,t,n,d,h};
 if(genericOld.filter(Boolean).length>=m-2*(8-k)){generic.push(desc);continue;}
 const roots=new Map();for(let i=0;i<m;i++)if(!genericOld[i])for(const eq of targets[i])for(const root of factors(eq))roots.set(root.join(','),root);
 for(const [key,root] of roots){
 if(!rem(d,root).length||!rem(h,root).length)continue;
 if(targets.filter((row,i)=>genericOld[i]||row.some(v=>!rem(v,root).length)).length<m-2*(8-k))continue;
 if(!byRoot.has(key))byRoot.set(key,[]);byRoot.get(key).push(desc);
 }
 }}
 const duplicate=(a,b,root)=>!rem(sub(mul(a.n,b.d),mul(b.n,a.d)),root).length&&!rem(sub(mul(a.h,sq(b.d)),mul(b.h,sq(a.d))),root).length;
 const distinct=[];for(const [key,V] of byRoot){const root=key.split(',').map(Number);if(S.some((s,i)=>S.slice(i+1).some(z=>!rem(sub(s,z),root).length)))continue;
 if(L.some((s,i)=>!rem(s,root).length||L.slice(i+1).some(z=>!rem(sub(s,z),root).length)))continue;
 const sites=[];for(const a of V)if(!sites.some(b=>duplicate(a,b,root)))sites.push(a);
 distinct.push({root,sites});}
 return {generic,distinct};}

function boundOneFresh(model,z){const check=(a)=>{if(a.some(x=>!Number.isSafeInteger(x)))throw Error("unsafe poly");return a;};const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),trim=a=>{let k=a.length;while(k&&a[k-1]===0)k--;return check(a.slice(0,k));},scale=(a,k)=>trim(a.map(t=>t*k)),sub=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)-(b[i]||0))),add=(a,b)=>sub(a,scale(b,-1)),mul=(a,b)=>{const c=Array(a.length+b.length).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c);},sq=a=>mul(a,a),prim=a=>{a=trim(a);if(!a.length)return a;const g=a.reduce(gcd,0)*Math.sign(a.at(-1));return a.map(x=>x/g);},rem=(a,b)=>{a=prim(a);while(a.length>=b.length&&a.length){const d=a.length-b.length,z=a.at(-1),w=b.at(-1);a=prim(sub(scale(a,w),[...Array(d).fill(0),...scale(b,z)]));}return a;};
 const root=z.root,els=[];function token(n,d){for(let i=0;i<els.length;i++)if(!rem(sub(mul(n,els[i][1]),mul(els[i][0],d)),root).length)return i;els.push([n,d]);return els.length-1;}
 for(const l of model.old)token(sq(l),[1]);const groups=new Map(),base=[];
 for(const [i,s] of z.sites.entries()){const row=model.P.map(x=>token(add(sq(sub(s.n,mul(x,s.d))),s.h),sq(s.d)));const fresh=[...new Set(row.filter(v=>v>=model.k))];
 if(!fresh.length)base.push(i);else if(fresh.length===1){let vv=groups.get(fresh[0]);if(!vv)groups.set(fresh[0],vv=[]);vv.push(i);}}
 const p=[...groups.values()].map(u=>[...base,...u]);if(!p.length)p.push(base);return {root,capacity:Math.max(...p.map(a=>a.length)),retained:p.filter(a=>a.length>=6)};}
function exceptionalRulers(model){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),keys=new Map();
 const push=(a,b)=>{if(!b)return;const S=model.P.map(([x,y])=>b*x-a*y).sort((a,b)=>a-b);if(new Set(S).size!==model.P.length)return;let C=S.map(x=>x-S[0]),d=C.reduce(gcd,0);C=C.map(x=>x/d);const rev=C.slice().reverse().map(x=>C.at(-1)-x),key=[C.join(','),rev.join(',')].sort()[0],sites=key.split(',').map(Number),D=new Set();for(const a of sites)for(const b of sites)if(a>b)D.add(a-b);keys.set(key,{sites,k:D.size});};
 const L=model.old;for(const [i,U] of L.entries()){push(...U);for(const V of L.slice(i+1))for(const e of [1,-1])push(U[0]+e*V[0],U[1]+e*V[1]);}
 return [...keys.values()];}

const fs=require('node:fs'),assert=require('node:assert/strict');const models=JSON.parse(fs.readFileSync("five-mark-linear-projections.json","utf8")).filter(z=>z.k>=7);const r=models.map(projectionSites);assert(r.every(z=>!z.generic.length));assert.deepEqual(r.map(v=>v.distinct.length),[992,921,989,0,0,0]);for(const [j,v] of r.entries())for(const z of v.distinct)if(z.sites.length>=6)assert(boundOneFresh(models[j],z).capacity<=1);console.log(JSON.stringify({factors:r.map(v=>v.distinct.length),collisionShapes:models.map(exceptionalRulers)}));
