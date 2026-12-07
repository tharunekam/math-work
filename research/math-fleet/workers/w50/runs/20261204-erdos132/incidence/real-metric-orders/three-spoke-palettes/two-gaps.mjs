// Standalone exact checker. Run with node two-gaps.mjs; no external data required.
const safe=n=>{if(!Number.isSafeInteger(n))throw Error("integer overflow");return n};
const trim=a=>{if(a.some(x=>!Number.isSafeInteger(x)))throw Error('unsafe coefficient');a=a.slice();while(a.length&&a[a.length-1]===0)a.pop();return a};
const add=(p,q,k=1)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>safe((p[i]||0)+safe(k*(q[i]||0)))));
const mul=(a,b)=>{let c=[];for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=safe((c[i+j]||0)+safe(a[i]*b[j]));return trim(c)};
const scale=(p,n)=>trim(p.map(x=>n*x));
function gcdInt(a,b){while(b)[a,b]=[b,a%b];return Math.abs(a)}
function prim(p){p=trim(p);if(!p.length)return [];let g=p.reduce(gcdInt,0)*Math.sign(p[p.length-1]);return p.map(x=>x/g)}
function profiles(r,s,t){
 const g=r+s-t,den=4*r*s-g*g,P=[],lev=[[],[1],[0,1]];
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++){
  const h=lev[i],u=add(h,lev[j],-1),v=add(h,lev[k],-1);
  const L=add(add(scale(u,2*r*s-g*s),scale(v,2*r*s-g*r)),scale(h,-den));
  const Q=add(add(scale(mul(u,u),s),scale(mul(u,v),-g)),scale(mul(v,v),r));
  P.push({idx:9*i+3*j+k,i,j,k,L,Q,u,v,r,s,g,den});
 }return P;
}
function values(P){const n=P.length,r=P[0].r,s=P[0].s,g=P[0].g,den=P[0].den,N0=r*s*(r+s-g);
 function E(i,j){const u=add(P[i].u,P[j].u,-1),v=add(P[i].v,P[j].v,-1);return add(add(scale(mul(u,u),s),scale(mul(u,v),-g)),scale(mul(v,v),r))}
 const ep=P.map((_,i)=>P.map((_,j)=>E(i,j)));
 function bank(i,j,a){const e=ep[i][j],w=a*den;const hit=P.map(z=>{const l=add(P[i].L,z.L,-1),q=add(P[i].Q,z.Q,-1);return add(mul(e,mul(l,l)),scale(mul(q,q),-w))});
  function label(k,l){const ekl=ep[k][l],pre=add(scale(add(ekl,P[i].Q,-1),w),scale(e,-N0));
   return [1,3].map(h=>add(scale(ekl,a),scale(e,-h))).concat([[],[1],[0,1]].map(h=>{const q=add(P[i].L,scale(h,den));return add(mul(pre,pre),scale(mul(e,mul(q,q)),-w))}));
  }return {hit,label,e,w}
 }
 return {bank};
}
function divs(n){n=Math.abs(n);let s=[];for(let i=1;i*i<=n;i++)if(n%i===0){s.push(i);if(i*i!==n)s.push(n/i)}return s}
const facCache=new Map;
function factors0(p){
 p=prim(p);if(p.length<=1)return[];if(p.length===2)return[p];
 if(!p[0])return [[0,1],...factors(p.slice(1))];
 const deg=p.length-1,lead=p[deg],cst=p[0];
 for(let v of divs(lead))for(let u0 of divs(cst))for(let u of [u0,-u0]){
  if(gcdInt(u,v)!==1)continue;
  const val=p.reduce((s,a,i)=>s+BigInt(a)*BigInt(u)**BigInt(i)*BigInt(v)**BigInt(deg-i),0n);if(val!==0n)continue;
  let a=p.slice(),res=[];for(let i=deg;i>=1;i--){res[i-1]=a[i]/v;if(!Number.isInteger(res[i-1]))throw Error('division');a[i-1]+=u*res[i-1]}
  return [[-u,v],...factors(res)];
 }
 if(deg===4){for(let a of divs(lead))for(let c0 of divs(cst))for(let c of [c0,-c0]){
  const d=lead/a,f=cst/c,det=d*c-a*f,k=p[2]-a*f-c*d;
  let options=[];
  if(det!==0)options=[[(p[3]*c-a*p[1])/det,(d*p[1]-f*p[3])/det]];
  else if(k)for(let b0 of divs(k))for(let b of [b0,-b0])options.push([b,k/b]);
  else options=[[0,p[3]/a],[p[3]/d,0]];
  for(let [b,e] of options)if(Number.isInteger(b)&&Number.isInteger(e)&&d*b+a*e===p[3]&&f*b+c*e===p[1]&&b*e===k)
     return [...factors([c,b,a]),...factors([f,e,d])];
 }}
 if(deg>4)throw Error('unexpected degree '+deg);return[p]
}
function factors(p){p=prim(p);let k=p.join(',');if(!facCache.has(k))facCache.set(k,factors0(p));return facCache.get(k)}
function residueZero(p,f){
 if(!p.length)return true;if(!f.length)return false;
 let a=p.map(BigInt),b=f.map(BigInt);while(a.length>=b.length){let t=a.at(-1),d=a.length-b.length,den=b.at(-1);for(let i=0;i<a.length;i++)a[i]*=den;
 for(let i=0;i<b.length;i++)a[d+i]-=t*b[i];while(a.length&&a.at(-1)===0n)a.pop();}
 return !a.length;
}
function rich(take,edges,i,j){
 if(take.length<6||!take.includes(i)||!take.includes(j))return false;
 function seek(t,W,C){if(W.length===6)return W.includes(i)&&W.includes(j)&&Math.max(...C)===2;
   if(take.length-t<6-W.length)return false;
   for(let k=t;k<take.length;k++){const v=take[k];if(v>i&&!W.includes(i)&&i!==v||v>j&&!W.includes(j)&&j!==v)return false;
    const old=Math.max(-1,...C);
    for(let cl=0;cl<=Math.min(2,old+1);cl++){
     if(C.filter(x=>x===cl).length>=3)continue;
     if((v===i&&W.includes(j)&&C[W.indexOf(j)]!==cl)||(v===j&&W.includes(i)&&C[W.indexOf(i)]!==cl))continue;
     if(W.some((w,b)=>(edges(v,w)&(C[b]===cl?1:2))===0))continue;
     if(seek(k+1,W.concat(v),C.concat(cl)))return true;
    }
   }return false}
 return seek(0,[],[]);
}
function candidatesExact(shape){
 const P=profiles(...shape),v=values(P),stats={pairs:0,generic:[],algebraic:[],maxDegree:0};
 for(let i=0;i<27;i++)for(let j=0;j<i;j++)for(let a of [1,3]){
  const q=v.bank(i,j,a);if(!q.e.length)continue;
  const check=(f,take)=>{const memo=new Map;
   return rich(take,(u,v)=>{let k=27*u+v;if(!memo.has(k)){const match=q.label(u,v).map(p=>residueZero(p,f));memo.set(k,(match[0]||match[1]?1:0)|(match.slice(2).some(x=>x)?2:0))}return memo.get(k)},i,j)};
  const gen=P.map((_,k)=>k).filter(k=>!q.hit[k].length);
  const fac=new Map;
  function gather(p){for(let f of factors(p)){if(f.length===2&&-f[0]<=f[1])continue;fac.set(f.join(','),f)}}
  for(const p of q.hit)gather(p);
  if(gen.length>=6&&gen.includes(i)&&gen.includes(j)){
   for(let k=0;k<gen.length;k++)for(let l=0;l<k;l++)for(const pp of q.label(gen[k],gen[l]))gather(pp);
   if(check([],gen))stats.generic.push({i,j,a,gen});
  }
  for(const f of fac.values()){
   if(residueZero(q.e,f))continue;const take=P.map((_,k)=>k).filter(k=>residueZero(q.hit[k],f));
   if(check(f,take)){stats.algebraic.push({i,j,a,f});stats.maxDegree=Math.max(stats.maxDegree,f.length-1)}
  }
  stats.pairs++;
 }
 return stats;
}
// Every stratum admitted by the algebraic sieve has radius-gap ratio
// in Q(sqrt(3)). Triples [x,y,z] represent (x+y*sqrt(3))/z, z>0.
const absI=x=>x<0n?-x:x;
function gcdI(a,b){a=absI(a);b=absI(b);while(b)[a,b]=[b,a%b];return a}
function F(x,y=0n,z=1n){if(Array.isArray(x))return x;x=BigInt(x);y=BigInt(y);z=BigInt(z);if(!z)throw Error('zero denominator');let d=gcdI(gcdI(x,y),z)*(z<0n?-1n:1n);return [x/d,y/d,z/d]}
function A(x,y){x=F(x);y=F(y);return F(x[0]*y[2]+x[2]*y[0],x[1]*y[2]+x[2]*y[1],x[2]*y[2])}
function N(x){x=F(x);return F(-x[0],-x[1],x[2])}
function S(x,y){return A(x,N(y))}
function M(x,y){x=F(x);y=F(y);return F(x[0]*y[0]+3n*x[1]*y[1],x[0]*y[1]+x[1]*y[0],x[2]*y[2])}
function I(x){x=F(x);return F(x[0]*x[2],-x[1]*x[2],x[0]**2n-3n*x[1]**2n)}
function sg(x){x=F(x);const [a,b]=x;const s=z=>z===0n?0:z>0n?1:-1;if(!a)return s(b);if(!b||s(a)===s(b))return s(a);return s(a)*s(a*a-3n*b*b)}
function poly(p,x){return p.reduceRight((v,c)=>A(M(v,x),c),F(0))}
function exactRoots(p){
 const k=p.join(',');let rr;
 if(p.length===2)rr=[F(-p[0],0,p[1])];
 else if(k==='1,4,1')rr=[F(-2,1),F(-2,-1)];
 else if(k==='6,-6,1')rr=[F(3,1),F(3,-1)];
 else if(k==='1,-6,6')rr=[F(3,1,6),F(3,-1,6)];
 else throw Error('unhandled root polynomial '+p);
 if(rr.length!==p.length-1||rr.some(t=>sg(poly(p,t)))||rr.length===2&&!sg(S(rr[0],rr[1])))throw Error('root check');
 return rr.filter(t=>sg(S(t,1))>0);
}
function exactPhysical(shape,cert){
 const P=profiles(...shape),v=values(P),r=shape[0],s=shape[1],den=P[0].den,g=P[0].g,N0=r*s*(r+s-g);
 const counts={},witnesses={};let tests=0;
 for(const row of cert.algebraic){const{i,j,a,f}=row,q=v.bank(i,j,a);
  for(const t of exactRoots(f)){
   tests++;
   const E=poly(q.e,t),B2=M(a*den,I(E)),w=a*den;if(sg(B2)<=0)continue;
   // sign of C + sqrt(B2)*D, retaining the positive branch
   function mix(C,D){const c=sg(C),d=sg(D);if(!c)return d;if(!d||c===d)return c;return c*sg(S(M(C,C),M(B2,M(D,D))))}
   const ell0=M(A(N0,M(B2,poly(P[i].Q,t))),I(den)),ell1=M(poly(P[i].L,t),I(den)),h=[0,1,t];
   const diff=(k,x)=>mix(S(ell0,x),A(ell1,h[k]));
   if(diff(0,0)<=0||diff(2,3)>=0||h.some((_,k)=>!diff(k,1)))continue;
   const take=P.map((_,k)=>k).filter(k=>!mix(poly(add(P[i].L,P[k].L,-1),t),poly(add(P[i].Q,P[k].Q,-1),t)));
   const memo=new Map;const edges=(k,l)=>{const key=k+','+l;if(memo.has(key))return memo.get(key);
    const u=poly(add(P[k].u,P[l].u,-1),t),v=poly(add(P[k].v,P[l].v,-1),t);
    const e=A(S(M(s,M(u,u)),M(g,M(u,v))),M(r,M(v,v)));const dist=M(M(B2,e),I(den));
    const mask=(!sg(S(dist,1))||!sg(S(dist,3))?1:0)|(h.some((_,b)=>!diff(b,dist))?2:0);
    memo.set(key,mask);return mask;
   };
   if(!rich(take,edges,i,j))continue;
   let tag='';
   for(const [name,lev] of [['rational',[F(1,0,4),F(3,0,4),F(7,0,4)]],['quadratic',[F(2,-1,2),F(1,0,2),F(2,1,2)]]])if(lev.every((x,k)=>!diff(k,x)))tag=name;
   if(!tag)throw Error('new actual palette '+[i,j,a,f]);
   counts[tag]=(counts[tag]||0)+1;witnesses[tag]={i,j,a,t:t.map(String),eligibleProfiles:take};
  }
 }
 return {tests,counts,witnesses};
}

function verify(){
 const shapes=[[1,1,1],[1,1,3],[3,3,1]];
 return shapes.map(shape=>{
   const cert=candidatesExact(shape);
   if(cert.generic.length)throw Error('unclassified continuous family');
   const result=exactPhysical(shape,cert);
   return {squaredTriangle:shape,nondegenerateBases:cert.pairs,genericRich:cert.generic.length,
     remainingAlgebraicBases:cert.algebraic.length,factors:[...new Set(cert.algebraic.map(q=>q.f.join(',')))].sort(),physical:result};
 });
}
console.log(JSON.stringify(verify(),null,2));
