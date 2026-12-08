function exactFixedRuler(data){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 function R(n,d=1){if(!Number.isSafeInteger(n)||!Number.isSafeInteger(d)||!d)throw Error("unsafe rational");const g=gcd(n,d)*Math.sign(d);return [n/g,d/g];}
 const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],dif=(a,b)=>add(a,neg(b)),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),square=a=>mul(a,a),toR=v=>v.split('/').map(Number),key=v=>v.join('/'),old=new Set();
 for(const a of data.S)for(const b of data.S)if(a>b)old.add(key(R((a-b)**2)));
 const loc=new Map();const save=(x,h)=>{if(h[0]<0)return;for(const e of h[0]?[1,-1]:[0]){const id=[key(x),key(h),e].join(':');loc.set(id,{x,h,e});}};
 for(const q of data.fixed)if(q.h!=="0/1")save(toR(q.x),toR(q.h));
 if(data.k===5){for(const l of new Set(data.fixed.flatMap(z=>z.fresh)))for(const i of [1,3,5])save(R(5,2),dif(toR(l),R(i*i,4)));}
 function squared(A,B){
 const c=add(square(dif(A.x,B.x)),add(A.h,B.h)),v=mul(R(4),mul(A.h,B.h)),s=-A.e*B.e;
 if(!s)return key(c);const p=Math.floor(Math.sqrt(v[0])),q=Math.floor(Math.sqrt(v[1]));
 if(p*p===v[0]&&q*q===v[1])return key(add(c,R(s*p,q)));
 return key(c)+(s>0?'+':'-')+'sqrt('+key(v)+')';
 }
 const pins=data.S.map(t=>({x:R(t),h:R(0),e:0})),V=[...loc.values()];
 const palette=V.map(x=>[...new Set(pins.map(p=>squared(x,p)).filter(d=>!old.has(d)))]),edges=V.map((x,i)=>V.slice(0,i).map(y=>squared(x,y)));
 let best=[],winners=[],nodes=0;const P=new Set(old);
 function dfs(v,sel){
 nodes++;if(sel.length>best.length){best=sel.slice();winners=[];}if(sel.length===best.length)winners.push(sel.slice());
 for(let i=v;i<V.length;i++){const added=[];for(const h of [...palette[i],...sel.map(j=>edges[i][j])]){if(!P.has(h)){P.add(h);added.push(h);if(P.size>8)break;}}
 if(P.size<=8)dfs(i+1,[...sel,i]);for(const z of added)P.delete(z);}
 }
 dfs(0,[]);return {S:data.S,k:data.k,vertices:V.length,extra:best.length,winners:winners.map(a=>a.map(i=>V[i])),example:best.map(i=>V[i]),nodes};
}
function triplePalette(z,model){
 const check=(a)=>{if(a.some(x=>!Number.isSafeInteger(x)))throw Error("unsafe poly");return a;};const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),trim=a=>{let k=a.length;while(k&&a[k-1]===0)k--;return check(a.slice(0,k));},scale=(a,k)=>trim(a.map(t=>t*k)),sub=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)-(b[i]||0))),add=(a,b)=>sub(a,scale(b,-1)),mul=(a,b)=>{const c=Array(a.length+b.length).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c);},sq=a=>mul(a,a),prim=a=>{a=trim(a);if(!a.length)return a;const g=a.reduce(gcd,0)*Math.sign(a.at(-1));return a.map(x=>x/g);},rem=(a,b)=>{a=prim(a);while(a.length>=b.length&&a.length){const d=a.length-b.length,z=a.at(-1),w=b.at(-1);a=prim(sub(scale(a,w),[...Array(d).fill(0),...scale(b,z)]));}return a;};

 const f=z.root,els=[],push=(n,d)=>{if(!els.some(([a,b])=>!rem(sub(mul(n,b),mul(a,d)),f).length))els.push([n,d]);};
 for(const l of model.old)push(sq(l),[1]);for(const q of z.sites){const den=sq(q.d);
 push(scale(q.h,4),den);for(const x of model.P)push(add(sq(sub(q.n,mul(q.d,x))),q.h),den);}
 return els.length;
}
function projectionSites(model){
 const check=(a)=>{if(a.some(x=>!Number.isSafeInteger(x)))throw Error("unsafe poly");return a;};const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),trim=a=>{let k=a.length;while(k&&a[k-1]===0)k--;return check(a.slice(0,k));},scale=(a,k)=>trim(a.map(t=>t*k)),sub=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)-(b[i]||0))),add=(a,b)=>sub(a,scale(b,-1)),mul=(a,b)=>{const c=Array(a.length+b.length).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c);},sq=a=>mul(a,a),prim=a=>{a=trim(a);if(!a.length)return a;const g=a.reduce(gcd,0)*Math.sign(a.at(-1));return a.map(x=>x/g);},rem=(a,b)=>{a=prim(a);while(a.length>=b.length&&a.length){const d=a.length-b.length,z=a.at(-1),w=b.at(-1);a=prim(sub(scale(a,w),[...Array(d).fill(0),...scale(b,z)]));}return a;};
 const divs=n=>{n=Math.abs(n);let r=[];for(let d=1;d*d<=n;d++)if(n%d===0){r.push(d);if(d*d!==n)r.push(n/d);}return r;};
 const factorMemo=new Map();function factors(v){v=prim(v);const k=v.join(',');if(factorMemo.has(k))return factorMemo.get(k);let out=[];
 if(v.length>=2){let rt=null;if(v.length===2)out=[v];else{
 if(!v[0])rt=[0,1];else search:for(const den of divs(v.at(-1)))for(const num of divs(v[0]))for(const s of [-1,1]){if(gcd(num,den)!==1)continue;const n=s*num;let z=0;for(let j=0;j<v.length;j++)z+=v[j]*n**j*den**(v.length-1-j);if(z===0){rt=[-n,den];break search;}}
 if(!rt)out=[v];else{let a=v.slice(),q=[];for(let j=v.length-1;j>0;j--){const g=a[j]/rt[1];if(!Number.isSafeInteger(g))throw Error('inexact division');q[j-1]=g;a[j-1]-=g*rt[0];}if(a[0])throw Error('bad quotient');out=[rt,...factors(q)];}}}
 const keys=[...new Set(out.map(x=>x.join(',')))];factorMemo.set(k,keys.map(x=>x.split(',').map(Number)));return factorMemo.get(k);}
 const k=model.k,S=model.P.map(trim),L=model.old.map(sq),byRoot=new Map(),generic=[];
 for(let A=0;A<6;A++)for(let B=A+1;B<6;B++){
 if(k===8&&(A!==0||B!==1))continue;
 const d=scale(sub(S[B],S[A]),2),dx=S.map(x=>sub(x,S[A])),c=S.map(x=>sub(sq(x),sq(S[A])));
 for(let r=0;r<k;r++)for(let t=0;t<k;t++){
 const n=add(sub(L[r],L[t]),c[B]),h=sub(mul(L[r],sq(d)),sq(sub(n,mul(d,S[A]))));
 if(!h.length)continue;
 const targets=S.map((x,i)=>L.map(l=>sub(mul(d,sub(add(L[r],c[i]),l)),scale(mul(n,dx[i]),2))));
 const genericOld=targets.map(row=>row.some(v=>!v.length));
 const desc={A,B,r,t,n,d,h};
 if(genericOld.filter(Boolean).length>=6-2*(8-k)){generic.push(desc);continue;}
 const roots=new Map();for(let i=0;i<6;i++)if(!genericOld[i])for(const eq of targets[i])for(const root of factors(eq))roots.set(root.join(','),root);
 for(const [key,root] of roots){
 if(!rem(d,root).length||!rem(h,root).length)continue;
 if(targets.filter((row,i)=>genericOld[i]||row.some(v=>!rem(v,root).length)).length<6-2*(8-k))continue;
 if(!byRoot.has(key))byRoot.set(key,[]);byRoot.get(key).push(desc);
 }
 }}
 const duplicate=(a,b,root)=>!rem(sub(mul(a.n,b.d),mul(b.n,a.d)),root).length&&!rem(sub(mul(a.h,sq(b.d)),mul(b.h,sq(a.d))),root).length;
 const distinct=[];for(const [key,V] of byRoot){const root=key.split(',').map(Number);if(S.some((s,i)=>S.slice(i+1).some(z=>!rem(sub(s,z),root).length)))continue;
 if(L.some((s,i)=>!rem(s,root).length||L.slice(i+1).some(z=>!rem(sub(s,z),root).length)))continue;
 const sites=[];for(const a of V)if(!sites.some(b=>duplicate(a,b,root)))sites.push(a);
 distinct.push({root,sites});}
 return {generic,distinct};}
const fs=require('node:fs'),assert=require('node:assert/strict');const shapes=JSON.parse(fs.readFileSync('six-isolated-capacities.json','utf8')),models=JSON.parse(fs.readFileSync('six-ruler-families.json','utf8'));const fixed=shapes.map(exactFixedRuler);assert.equal(Math.max(...fixed.map(x=>x.extra)),6);assert.equal(fixed.filter(x=>x.extra===6).length,1);assert.equal(fixed[0].winners.length,3);const f=projectionSites(models[0]).distinct.filter(q=>q.sites.length===3);assert.equal(f.length,10);assert(f.every(z=>triplePalette(z,models[0])>8));console.log(JSON.stringify({isolatedWinners:fixed[0].winners,threeSiteFactors:f.map(z=>[z.root,triplePalette(z,models[0])])}));
