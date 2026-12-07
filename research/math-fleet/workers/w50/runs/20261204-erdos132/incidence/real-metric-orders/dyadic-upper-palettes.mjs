function arithmetic(rad=0n){
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){const r=a%b;a=b;b=r}return a}
 function q(a,b=0n,d=1n){a=BigInt(a);b=BigInt(b);d=BigInt(d);if(d===0n)throw Error('zero denominator');if(!rad)b=0n;const g=gcd(gcd(a,b),d)*(d<0n?-1n:1n);return [a/g,b/g,d/g]}
 const n=x=>Array.isArray(x)?x:q(x);
 const add=(x,y)=>{const [a,b,c]=n(x),[d,e,f]=n(y);return q(a*f+c*d,b*f+c*e,c*f)};
 const neg=x=>{const[a,b,c]=n(x);return q(-a,-b,c)};
 const sub=(x,y)=>add(x,neg(y));
 const mul=(x,y)=>{const [a,b,c]=n(x),[d,e,f]=n(y);return q(a*d+rad*b*e,a*e+b*d,c*f)};
 const div=(x,y)=>{const [a,b,c]=n(y);return mul(x,q(c*a,-c*b,a*a-rad*b*b))};
 const eq=(x,y)=>{const [a,b]=sub(x,y);return a===0n&&b===0n};
 const sign=x=>{const [a,b]=n(x);if(!b)return Math.sign(Number(a));if(!a)return Math.sign(Number(b));if((a>0n)===(b>0n))return a>0n?1:-1;return (a>0n?1:-1)*Math.sign(Number(a*a-rad*b*b))};
 const show=x=>{const [a,b,c]=n(x);return b?'('+a.toString()+'+'+b.toString()+'sqrt('+rad.toString()+'))/'+c.toString():c===1n?a.toString():a.toString()+'/'+c.toString()};
 return {q,add,sub,mul,div,eq,sign,show,rad};
}

function quadRoots(A,B,C){const rr=arithmetic();
 if(!A[0])return B[0]?[[rr,rr.div(rr.neg?rr.neg(C):rr.sub(0,C),B)]]:[];
 const a=A[0]*B[2]*C[2],b=A[2]*B[0]*C[2],c=A[2]*B[2]*C[0],v=b*b-4n*a*c;if(v<0n)return [];
 let t=v;if(v){for(;;){const u=(t+v/t)/2n;if(u>=t)break;t=u}}
 if(t*t===v)return [1n,-1n].map(s=>[rr,rr.q(-b+s*t,0n,2n*a)]);
 const f=arithmetic(v);return [1n,-1n].map(s=>[f,f.q(-b,s,2n*a)]);
}
function certifyDiamond(){
 const Q=arithmetic(),P=[];for(let i=0;i<3;i++)for(let j=i;j<3;j++)for(let k=0;k<3;k++)for(let l=k;l<3;l++){
  const coeff=t=>+(i===t)+(j===t)-(k===t)-(l===t),a=coeff(1),b=coeff(2);if(!a&&!b)continue;
  P.push({a,b,w:(i===j?1:2)*(k===l?1:2),key:[i,j,k,l].join(''),value(f,B,C){const v=[f.q(0),B,C],u=f.div(f.sub(v[j],v[i]),2),z=f.div(f.sub(v[l],v[k]),2);return f.sub(f.add(f.add(f.div(f.mul(u,u),3),f.mul(z,z)),f.div(3,4)),f.div(f.add(v[i],v[j]),2))}})
 }
 const result=new Map();let zeroFamilies=0;
 function test(f,B,C,p){if(f.sign(B)<=0||f.sign(f.sub(C,B))<=0)return;const lo=p.value(f,B,C),r=[lo,f.add(lo,B),f.add(lo,C)];
 if(f.sign(lo)<=0||f.sign(f.sub(3,r[2]))<=0||r.some(x=>f.eq(x,1)))return;
 const reports=P.filter(h=>f.eq(f.add(f.mul(h.a,B),f.mul(h.b,C)),1)&&f.eq(h.value(f,B,C),lo)),count=reports.reduce((n,h)=>n+h.w,0);if(count>=5){const radii=r.map(f.show);result.set(radii.join(','),{radii,count,profiles:reports.map(h=>h.key)})}}
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){const p=P[i],q=P[j],det=p.a*q.b-p.b*q.a;
 if(det){test(Q,Q.div(q.b-p.b,det),Q.div(p.a-q.a,det),p);continue}
 if(p.a!==q.a||p.b!==q.b)continue;
 const coords=(f,t)=>[f.add(p.a?f.div(1,p.a):0,f.mul(p.b,t)),f.sub(p.a?0:f.div(1,p.b),f.mul(p.a,t))];
 const g=t=>{const [B,C]=coords(Q,t);return Q.sub(p.value(Q,B,C),q.value(Q,B,C))},c=g(0),g1=g(1),g2=g(-1),a=Q.sub(Q.div(Q.add(g1,g2),2),c),b=Q.div(Q.sub(g1,g2),2);
 if(Q.eq(a,0)&&Q.eq(b,0)&&Q.eq(c,0))zeroFamilies++;
 for(const [f,t] of quadRoots(a,b,c))test(f,...coords(f,t),p);
 }
 if(zeroFamilies)throw Error('unchecked pencil of observers');
 return {profileTypes:P.length,identical_pencils:zeroFamilies,rich:[...result.values()]};
}
function layeredTransversals() {
 const F=arithmetic(3n),{q,add,sub,mul,div,eq,sign,show}=F;
 const square=x=>mul(x,x),dist=(a,b)=>add(square(sub(a[0],b[0])),square(sub(a[1],b[1])));
 const norm=x=>add(square(x[0]),square(x[1])),base=[[q(0),q(0)],[q(1),q(0)],[q(1,0,2),q(0,1,2)]];
 function observers(pins,pal){
   const [a,b,c]=pins;const u=b.map((x,i)=>mul(2,sub(x,a[i]))),v=c.map((x,i)=>mul(2,sub(x,a[i]))),det=sub(mul(u[0],v[1]),mul(u[1],v[0]));
   if(eq(det,0))throw Error('collinear pins');
   const list=[];
   for(const e of pal)for(const f of pal)for(const g of pal){
     const h=add(sub(norm(b),norm(a)),sub(e,f)),j=add(sub(norm(c),norm(a)),sub(e,g));
     const x=[div(sub(mul(h,v[1]),mul(u[1],j)),det),div(sub(mul(u[0],j),mul(h,v[0])),det)];
     if(!eq(dist(x,a),e))continue;
     if(!eq(dist(x,b),f)||!eq(dist(x,c),g))throw Error('observer mismatch');list.push(x)
   }return list
 }
 const report=[];
 for(const t of [q(1,0,3),q(3),q(2,-1),q(2,1)]){
   const pal=[q(1),t],opts=observers(base,pal),large=new Map();let tested=0;
   for(const z of opts){
     const pins=[...base,z],pool=pins.map((p,i)=>observers(pins.filter((_,j)=>j!==i),pal).map(a=>({a,s:dist(a,p)})).filter(o=>sign(o.s)>0));
     const scales=new Map();
     for(const cells of pool)for(const o of cells)for(const s of [o.s,div(o.s,3)])if(pal.every(e=>sign(sub(mul(3,s),e))>0&&!eq(s,e)))scales.set(show(s),s);
     for(const s of scales.values()){
       const allowedInner=x=>eq(x,s)||eq(x,mul(3,s));
       const extra=pool.flatMap((ps,i)=>ps.filter(o=>allowedInner(o.s)).map(o=>({idx:i,a:o.a})));
       function dfs(at,chosen){
         const n=4+chosen.length,ss=[1,1,1,1];for(const v of chosen)ss[v.idx]++;
         const cross=(n*n-ss.reduce((k,v)=>k+v*v,0))/2;tested++;
         if(cross>2*n){const rec=large.get(show(s))||{sizes:new Set(),crossUnits:pal.map(e=>show(div(e,s))),scaleNorm:show(q(s[0]*s[0]-3n*s[1]*s[1],0,s[2]*s[2]))};rec.sizes.add(n);large.set(show(s),rec)}
         for(let j=at;j<extra.length;j++){const v=extra[j];if(ss[v.idx]>=4||!chosen.every(w=>w.idx===v.idx?allowedInner(dist(v.a,w.a)):pal.some(e=>eq(dist(v.a,w.a),e))))continue;dfs(j+1,[...chosen,v])}
       }
       dfs(0,[])
     }
   }
   report.push({otherSquaredLength:show(t),tested,richScales:[...large.entries()].map(([scale,r])=>({scale,sizes:[...r.sizes].sort((a,b)=>a-b),crossUnits:r.crossUnits,scaleNorm:r.scaleNorm}))})
 }return report
}
function twoBankAudit(){
 const F=arithmetic(3n),{q,add,sub,mul,eq,sign,show}=F;
 const square=x=>mul(x,x),abs=x=>sign(x)<0?sub(0,x):x;
 const rows=[];
 for(const palette of [[q(1,0,4),q(3,0,4)],[q(3,0,4),q(9,0,4)],[q(2,-1,2),q(1,0,2)],[q(6,-3,2),q(3,0,2)],[q(1,0,2),q(2,1,2)]].map(xs=>[...xs,q(1),q(3)].sort((a,b)=>sign(sub(a,b))))){
   const maxima=new Map();let visited=0;
   for(const m of palette){const allowed=palette.filter(d=>sign(sub(m,d))>=0),pool=[];
     for(const e of allowed)for(const f of allowed){const u=add(sub(e,f),m),v=sub(mul(4,mul(m,e)),square(u));
       if(sign(v)<0)continue;pool.push([u,v]);if(sign(v)>0)pool.push([u,sub(0,v)])
     }
     const match=(a,b,d)=>{const h=sub(add(square(sub(a[0],b[0])),add(abs(a[1]),abs(b[1]))),mul(4,mul(m,d))),prod=mul(a[1],b[1]);return sign(h)===sign(prod)&&eq(square(h),mul(4,abs(prod)))};
     const code=(a,b)=>allowed.findIndex(d=>match(a,b,d));
     function visit(chosen,available,counts){
       visited++;const s=chosen.length,rec=maxima.get(s)||palette.map(()=>0);counts.forEach((n,i)=>rec[i]=Math.max(rec[i],n));maxima.set(s,rec);
       for(let i=0;i<available.length;i++){const x=available[i],cs=counts.slice();
         for(const v of chosen){const j=code(x,v);if(j<0)throw Error('missing compatibility');cs[j]++}
         visit([...chosen,x],available.slice(i+1).filter(w=>code(w,x)>=0),cs)
       }
     }
     const c=palette.map(x=>Number(eq(x,m)));visit([[q(0),q(0)],[mul(2,m),q(0)]],pool,c);
   }
   const fixed=palette.map((x,i)=>[x,i]).filter(([_,i])=>[...maxima].every(([s,r])=>r[i]<=s)).map(([x])=>show(x));
   rows.push({squaredPalette:palette.map(show),anchoredSubsets:visited,maximumFrequenciesBySize:Object.fromEntries([...maxima].sort((a,b)=>a[0]-b[0])),universallySparse:fixed});
 }
 return rows
}
function fiveObserverParents(){
 const F=arithmetic(3n),{q,add,sub,mul,eq,sign,show}=F;
 const square=x=>mul(x,x),abs=x=>sign(x)<0?sub(0,x):x;
 const rows=[];
 for(const palette of [[q(1),q(3),q(4),q(7),q(12)]]){
   const maxima=new Map();let visited=0;
   for(const m of palette){const allowed=palette.filter(d=>sign(sub(m,d))>=0),pool=[];
     for(const e of allowed)for(const f of allowed){const u=add(sub(e,f),m),v=sub(mul(4,mul(m,e)),square(u));
       if(sign(v)<0)continue;pool.push([u,v]);if(sign(v)>0)pool.push([u,sub(0,v)])
     }
     const match=(a,b,d)=>{const h=sub(add(square(sub(a[0],b[0])),add(abs(a[1]),abs(b[1]))),mul(4,mul(m,d))),prod=mul(a[1],b[1]);return sign(h)===sign(prod)&&eq(square(h),mul(4,abs(prod)))};
     const code=(a,b)=>allowed.findIndex(d=>match(a,b,d));
     function visit(chosen,available,counts){
       visited++;const s=chosen.length,rec=maxima.get(s)||palette.map(()=>0);counts.forEach((n,i)=>rec[i]=Math.max(rec[i],n));maxima.set(s,rec);
       for(let i=0;i<available.length;i++){const x=available[i],cs=counts.slice();
         for(const v of chosen){const j=code(x,v);if(j<0)throw Error('missing compatibility');cs[j]++}
         visit([...chosen,x],available.slice(i+1).filter(w=>code(w,x)>=0),cs)
       }
     }
     const c=palette.map(x=>Number(eq(x,m)));visit([[q(0),q(0)],[mul(2,m),q(0)]],pool,c);
   }
   const fixed=palette.map((x,i)=>[x,i]).filter(([_,i])=>[...maxima].every(([s,r])=>r[i]<=s)).map(([x])=>show(x));
   rows.push({squaredPalette:palette.map(show),anchoredSubsets:visited,maximumFrequenciesBySize:Object.fromEntries([...maxima].sort((a,b)=>a[0]-b[0])),universallySparse:fixed});
 }
 return rows
}
console.log(JSON.stringify({ twoColorTransversals:layeredTransversals(),twoColorPalettes:twoBankAudit(),fiveDiamondObservers:certifyDiamond(),fiveObserverParents:fiveObserverParents() },null,2));
