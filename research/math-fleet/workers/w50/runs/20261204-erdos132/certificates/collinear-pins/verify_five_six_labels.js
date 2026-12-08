function sixLabelFive(model){
 const check=(a)=>{if(a.some(x=>!Number.isSafeInteger(x)))throw Error("unsafe poly");return a;};const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),trim=a=>{let k=a.length;while(k&&a[k-1]===0)k--;return check(a.slice(0,k));},scale=(a,k)=>trim(a.map(t=>t*k)),sub=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)-(b[i]||0))),add=(a,b)=>sub(a,scale(b,-1)),mul=(a,b)=>{const c=Array(a.length+b.length).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c);},sq=a=>mul(a,a),prim=a=>{a=trim(a);if(!a.length)return a;const g=a.reduce(gcd,0)*Math.sign(a.at(-1));return a.map(x=>x/g);},rem=(a,b)=>{a=prim(a);while(a.length>=b.length&&a.length){const d=a.length-b.length,z=a.at(-1),w=b.at(-1);a=prim(sub(scale(a,w),[...Array(d).fill(0),...scale(b,z)]));}return a;};
 const divs=n=>{n=Math.abs(n);let r=[];for(let d=1;d*d<=n;d++)if(n%d===0){r.push(d);if(d*d!==n)r.push(n/d);}return r;};
 const factorMemo=new Map();function factors(v){v=prim(v);const k=v.join(',');if(factorMemo.has(k))return factorMemo.get(k);let out=[];
 if(v.length>=2){let rt=null;if(v.length===2)out=[v];else{
 if(!v[0])rt=[0,1];else search:for(const den of divs(v.at(-1)))for(const num of divs(v[0]))for(const s of [-1,1]){if(gcd(num,den)!==1)continue;const n=s*num;let z=0;for(let j=0;j<v.length;j++)z+=v[j]*n**j*den**(v.length-1-j);if(z===0){rt=[-n,den];break search;}}
 if(!rt)out=[v];else{let a=v.slice(),q=[];for(let j=v.length-1;j>0;j--){const g=a[j]/rt[1];if(!Number.isSafeInteger(g))throw Error('inexact division');q[j-1]=g;a[j-1]-=g*rt[0];}if(a[0])throw Error('bad quotient');out=[rt,...factors(q)];}}}
 const keys=[...new Set(out.map(x=>x.join(',')))];factorMemo.set(k,keys.map(x=>x.split(',').map(Number)));return factorMemo.get(k);}

 const S=model.P.map(trim),L=model.old.map(sq),C=[],roots=new Map(),generic=[],exceptions=new Map(),seen=new Map();
 const eq=(n,d,f)=>f?!rem(n,f).length:!trim(n).length;
 const same=(a,b,f)=>eq(sub(mul(a[0],b[1]),mul(b[0],a[1])),null,f);
 const id=(a,b,f)=>same([a.n,a.d],[b.n,b.d],f)&&same([a.h,sq(a.d)],[b.h,sq(b.d)],f);
 function addDesc(n,d,anchor,r){const h=sub(mul(L[r],sq(d)),sq(sub(n,mul(d,S[anchor]))));if(!h.length)return;
 const sp=S.map(x=>sub(mul(d,add(L[r],sub(sq(x),sq(S[anchor])))),scale(mul(n,sub(x,S[anchor])),2)));
 const q={n,d,h,sp};if(!C.some(v=>id(q,v,null)))C.push(q);}
 for(let A=0;A<5;A++)for(let B=A+1;B<5;B++)for(let r=0;r<6;r++){
 for(let t=0;t<6;t++)addDesc(add(sub(L[r],L[t]),sub(sq(S[B]),sq(S[A]))),scale(sub(S[B],S[A]),2),A,r);
 for(let i=0;i<5;i++)addDesc(add(S[A],S[B]),[2],i,r);}
 function fresh(q,f){const lv=L.map(l=>[l,[1]]),out=[];for(const v of q.sp){const e=[v,q.d];if(![...lv,...out].some(x=>same(x,e,f)))out.push(e);}return out;}
 for(const [i,q] of C.entries()){const g=fresh(q,null);if(g.length<=2){generic.push(i);continue;}
 const polys=[];for(const [j,v] of q.sp.entries()){for(const w of L)polys.push(sub(v,mul(q.d,w)));for(const w of q.sp.slice(j+1))polys.push(sub(v,w));}
 const F=new Map();for(const v of polys)if(v.length)for(const f of factors(v))F.set(f.join(','),f);
 for(const [key,f] of F){if(eq(q.d,null,f)||eq(q.h,null,f))continue;if(fresh(q,f).length<=2){if(!exceptions.has(key))exceptions.set(key,[]);exceptions.get(key).push(i);}}}
 function cap(labels){const P=new Set(labels.flat());let max=0;let lists=[];
 for(const a of [-1,...P])for(const b of [-1,...P])if(a<=b){const keep=[];for(let i=0;i<labels.length;i++)if(labels[i].every(t=>t===a||t===b))keep.push(i);max=Math.max(max,keep.length);if(keep.length>=6)lists.push(keep);}
 return {max,lists};}
 function groups(indices,f){
 const ok=[];for(const i of indices){const q=C[i];if(f&&(eq(q.d,null,f)||eq(q.h,null,f)))continue;if(!ok.some(j=>id(q,C[j],f)))ok.push(i);}
 const tags=[],labels=ok.map(i=>fresh(C[i],f).map(a=>{let j=tags.findIndex(b=>same(a,b,f));if(j<0){j=tags.length;tags.push(a);}return j;}));const w=cap(labels);
 return {indices:ok,labels,tags,...w};
 }
 const G=groups(generic,null);
 for(const [i,a] of G.tags.entries())for(const b of [...G.tags.slice(i+1),...L.map(l=>[l,[1]])]){
 const u=sub(mul(a[0],b[1]),mul(b[0],a[1]));if(!u.length)continue;
 // Denominator factors are irrelevant; otherwise a quartic must be handled separately.
 let v=prim(u);for(const den of [a[1],b[1]])if(den.length===2&&!rem(v,prim(den)).length){const pol=prim(den),q=[];let y=v.slice();for(let j=v.length-1;j>0;j--){const a=y[j]/pol[1];if(!Number.isSafeInteger(a))throw Error('division');q[j-1]=a;y[j-1]-=a*pol[0];}v=prim(q);}
 if(v.length>4)throw Error('quartic pair '+JSON.stringify(v));for(const f of factors(v)){const k=f.join(',');if(!exceptions.has(k))exceptions.set(k,[]);}}
 const result=[];for(const [key,v] of exceptions){const f=key.split(',').map(Number);if(L.some((x,i)=>eq(x,null,f)||L.slice(i+1).some(y=>eq(sub(x,y),null,f))))continue;
 const r=groups([...generic,...v],f);result.push({f,max:r.max,...(r.max>=6?{indices:r.indices,lists:r.lists.map(l=>l.map(j=>r.indices[j]))}:{})});}
 return {C,generic,G,results:result};
}
const fs=require('node:fs'),assert=require('node:assert/strict');const models=JSON.parse(fs.readFileSync("five-mark-linear-projections.json","utf8")).filter(z=>z.k===6);const x=models.map(sixLabelFive);assert.deepEqual(x.map(z=>z.C.length),[417,456]);assert.deepEqual(x.map(z=>z.results.length),[479,463]);assert(x.every(z=>z.G.max===1&&z.results.every(v=>v.max<=3)));console.log(JSON.stringify(x.map(z=>({descriptors:z.C.length,generic:z.generic.length,exceptional:z.results.length,max:Math.max(...z.results.map(v=>v.max))}))));
