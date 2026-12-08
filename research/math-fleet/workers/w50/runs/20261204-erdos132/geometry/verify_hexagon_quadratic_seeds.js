function hexagonResearch(){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const R=(n,d=1)=>{if(!Number.isSafeInteger(n)||!Number.isSafeInteger(d)||!d)throw Error("unsafe rational");const g=gcd(n,d)*Math.sign(d);return [n/g,d/g];};
 const rp=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),rm=(a,b)=>R(a[0]*b[0],a[1]*b[1]),neg=a=>R(-a[0],a[1]),rs=(a,b)=>rp(a,neg(b)),rv=a=>R(a[1],a[0]),rn=(a,k)=>rm(a,R(k)),rr=a=>rm(a,a);
 const zer=()=>new Map(),rat=a=>a[0]?new Map([[1,a]]):zer();
 function inc(v,k,r){const t=rp(v.get(k)||R(0),r);if(t[0])v.set(k,t);else v.delete(k);}
 function add(a,b){const v=new Map(a);for(const [k,r] of b)inc(v,k,r);return v;}
 function sub(a,b){const v=new Map(a);for(const [k,r] of b)inc(v,k,neg(r));return v;}
 function mul(a,b){const v=new Map();for(const [i,u] of a)for(const [j,w] of b){const g=gcd(i,j);inc(v,(i/g)*(j/g),rn(rm(u,w),g));}return v;}
 const key=a=>[...a].sort((u,v)=>u[0]-v[0]).map(([k,q])=>q.join('/')+'*'+k).join('+')||'0';
 function sqrt(q){if(q[0]<0)throw Error("negative radical");if(!q[0])return zer();let n=q[0]*q[1],s=1;if(!Number.isSafeInteger(n))throw Error('radicand overflow');for(let i=2;i*i<=n;i++)while(n%(i*i)===0){s*=i;n/=i*i;}return new Map([[n,R(s,q[1])]]);}
 const nk=a=>add(add(mul(a[0],a[0]),mul(a[0],a[1])),mul(a[1],a[1])),dist=(a,b)=>nk([sub(a[0],b[0]),sub(a[1],b[1])]),pk=p=>p.map(key).join(';');
 const A=[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]],P=A.map(z=>z.map(x=>rat(R(x)))),O=[1,3,4].map(z=>R(z)),Ok=new Set(O.map(x=>key(rat(x)))),rNorm=v=>v[0]*v[0]+v[0]*v[1]+v[1]*v[1],perp=z=>[-z[0]-2*z[1],2*z[0]+z[1]],origin=[zer(),zer()];
 const point=(a,v,b,w)=>a.map((x,i)=>add(rat(x),mul(b,rat(rm(w,R(v[i]))))));
 function circles(rads,addPoint){for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
 const V=A[j].map((x,k)=>x-A[i][k]),D=rNorm(V),B=perp(V);
 for(const r of rads)for(const s of rads){const lam=rm(rp(R(D),rs(r,s)),R(1,2*D)),h=rm(rs(r,rn(rr(lam),D)),R(1,3*D));if(h[0]<0)continue;
 const Z=A[i].map((x,k)=>rp(R(x),rn(lam,V[k]))),b=sqrt(h);for(const sign of [1,-1])addPoint(point(Z,B,b,R(sign)));}}}
 function axes(rads,addPoint){for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){let v=A[i].map((x,k)=>x+A[j][k]);if(!v.some(Boolean))v=perp(A[i]);const D=rNorm(v);for(const c of A)for(const r of rads){const v2=2*v[0]*c[0]+v[1]*c[0]+v[0]*c[1]+2*v[1]*c[1],d=rs(R(v2*v2),rn(rs(R(1),r),4*D));if(d[0]<0)continue;
 const rt=sqrt(d);for(const sign of [1,-1]){const t=mul(add(rat(R(v2)),mul(rt,rat(R(sign)))),rat(R(1,2*D)));addPoint(v.map(x=>mul(t,rat(R(x)))));}}}}
  const seeds=new Map();function seed(v){if(key(nk(v))==='1/1*1'||pk(v)===pk(origin))return;const D=new Map(O.map(x=>[key(rat(x)),rat(x)]));for(const pin of P){const z=dist(v,pin);D.set(key(z),z);}if(D.size<5||D.size>8)return;const fresh=[...D.keys()].filter(x=>!Ok.has(x)).sort().join('|');if(!seeds.has(fresh))seeds.set(fresh,{v,D:[...D.values()],members:new Set()});seeds.get(fresh).members.add(pk(v));}
 circles(O,seed);axes(O,seed);
 function grade(z){const K=new Set(z.D.map(key)),pool=new Map();
 function record(v){const k=pk(v);if(key(nk(v))==='1/1*1'||pool.has(k))return;const sp=P.map(p=>key(dist(v,p))),d=key(dist(v,z.v));if(new Set([...K,...sp,d]).size<=8)pool.set(k,{v,sp});}
 for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<6;c++){const u=A[b][0]-A[a][0],v=A[b][1]-A[a][1],w=A[c][0]-A[a][0],t=A[c][1]-A[a][1],B=2*u+v,C=u+2*v,E=2*w+t,F=w+2*t,det=B*F-C*E;if(!det)throw Error('collinear pins');const den=rat(R(1,det));
 for(const i of z.D)for(const j of z.D)for(const k of z.D){const m=sub(i,j),n=sub(i,k),pt=[mul(den,sub(mul(m,rat(R(F))),mul(n,rat(R(C))))),mul(den,sub(mul(n,rat(R(B))),mul(m,rat(R(E)))))];if(key(dist(pt,P[a]))===key(i))record(pt);}}
 const sk=pk(z.v);if(!pool.has(sk))throw Error('seed missing');pool.delete(sk);const pts=[...pool.values()],col=new Set(K);let max=0;
 function dfs(S,V){max=Math.max(max,S.length);for(let i=0;i<V.length&&S.length+V.length-i>max;i++){const a=V[i],vals=[...a.sp,key(dist(a.v,z.v)),...S.map(x=>key(dist(x.v,a.v)))],extra=[];for(const v of vals)if(!col.has(v)){col.add(v);extra.push(v);}if(col.size<=8)dfs([...S,a],V.slice(i+1));for(const v of extra)col.delete(v);}}
 dfs([],pts);return {seed:sk,squares:[...K],candidate:pts.length,max:7+max};}
 for(const z of seeds.values()){const all=new Set();let [a,b]=z.v;for(let j=0;j<6;j++){all.add(pk([a,b]));all.add(pk([add(a,b),sub(zer(),b)]));[a,b]=[sub(zer(),b),add(a,b)];}if([...z.members].some(x=>!all.has(x)))throw Error('orbit mismatch');}return {seeds:[...seeds.values()],grade,pk};}
function hexQuadraticField(){
 const exp=270,F=1n<<BigInt(exp),fac=2145n;function pow(a,j,p){let x=1n;for(;j;j>>=1n,a=a*a%p)if(j&1n)x=x*a%p;return x;}
 let p,k,w;outer:for(k=fac;k<F;k+=2n*fac){p=k*F+1n;for(w=2n;w<=32n;w++)if(pow(w,(p-1n)/2n,p)===p-1n)break outer;}if(k>=F||p<=(1n<<256n))throw Error('bad Proth');
 const mod=x=>(x%p+p)%p,inv=x=>pow(mod(x),p-2n,p),pack=(a,b)=>mod(a)+p*mod(b);
 const add=(a,b)=>pack(a%p+b%p,a/p+b/p),sub=(a,b)=>pack(a%p-b%p,a/p-b/p),mul=(a,b)=>pack(a%p*(b%p)+w*(a/p)*(b/p),a%p*(b/p)+a/p*(b%p)),scale=(a,n)=>mul(a,mod(BigInt(n))),zero=0n,roots=new Map();
 function root(d){d=mod(d);if(!d)return 0n;if(roots.has(d))return roots.get(d);let v=d,ext=pow(v,(p-1n)/2n,p)!==1n;if(ext)v=mod(v*inv(w));
 let a=pow(v,(k+1n)/2n,p),t=pow(v,k,p),c=pow(w,k,p),m=exp;while(t!==1n){let i=1,z=t*t%p;while(z!==1n&&i<m){z=z*z%p;i++;}if(i>=m)throw Error('sqrt');const b=pow(c,1n<<BigInt(m-i-1),p);a=a*b%p;c=b*b%p;t=t*c%p;m=i;}
 const r=ext?pack(0n,a):a;if(mul(r,r)!==d)throw Error('incorrect root');roots.set(d,r);return r;}
 function embed(s){let z=0n;for(const [d,[n,b]] of s){const a=root(BigInt(d));if(a>=p)throw Error('base field not split');z=mod(z+mod(BigInt(n)*inv(BigInt(b)))*a);}return z;}
 const A=[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]],P=A.map(v=>v.map(x=>mod(BigInt(x)))),nk=v=>add(add(mul(v[0],v[0]),mul(v[0],v[1])),mul(v[1],v[1])),dist=(a,b)=>nk(a.map((x,i)=>sub(x,b[i]))),norm=v=>v[0]*v[0]+v[0]*v[1]+v[1]*v[1],perp=v=>[-v[0]-2*v[1],2*v[0]+v[1]],dirs=[[1,0],[0,1],[-1,1],[1,1],[-1,2],[-2,1]];
 function grade(seed){const S=seed.v.map(embed),K=new Set(seed.D.map(embed)),Q=[...K],cand=new Map();if(Q.length!==seed.D.length||K.has(0n))throw Error('palette collapse');
 function record(v){const id=v.join(',');if(cand.has(id)||nk(v)===1n||id===S.join(','))return;const spec=[...new Set([...P.map(a=>dist(v,a)),dist(v,S)].filter(x=>!K.has(x)))];if(spec.length+Q.length<=8)cand.set(id,{v,spec});}
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){const V=A[j].map((x,k)=>x-A[i][k]),D=BigInt(norm(V)),B=perp(V),inv2=inv(2n*D),inv3=inv(3n*D);
 for(const r of Q)for(const s of Q){const lambda=mod((D+r-s)*inv2),h=mod((r-lambda*lambda*D)*inv3),w=root(h);for(const u of [w,sub(0n,w)]){const v=A[i].map((x,k)=>add(mod(BigInt(x)+lambda*BigInt(V[k])),scale(u,B[k])));if(dist(v,P[i])!==r||dist(v,P[j])!==s)throw Error('circle intersection');record(v);}}}
 for(const v of dirs){const D=BigInt(norm(v)),div=inv(2n*D);for(const c of A){const u=BigInt(2*v[0]*c[0]+v[1]*c[0]+v[0]*c[1]+2*v[1]*c[1]);for(const r of Q){const w=root(mod(u*u-4n*D*(1n-r)));for(const a of [w,sub(0n,w)]){const t=mul(add(mod(u),a),div);record(v.map(x=>scale(t,x)));}}}}
 const Z=[...cand.values()];let best=0,visits=0;
 function dfs(S,V,col){visits++;best=Math.max(best,S.length);for(let j=0;j<V.length&&S.length+V.length-j>best;j++){const b=V[j],colors=new Set([...col,...b.spec]);for(const a of S){const d=dist(a.v,b.v);if(!K.has(d))colors.add(d);}if(colors.size+K.size<=8)dfs([...S,b],V.slice(j+1),colors);}}
 dfs([],Z,new Set());const baseMax=7+best;
 if(Q.length!==5)return {q:Q.length,candidates:Z.length,max:baseMax,visits};
 const W=new Set();function both(a){W.add(a);W.add(sub(0n,a));}
 for(const old of Q)both(root(mod(3n*old*inv(4n))));
 for(const b of [-1n,0n,1n]){const h=root(b*b+4n);for(const s of [h,sub(0n,h)])W.add(mul(add(mod(b),s),inv(2n)));}
 let forced=0,paletteCount=0,poolMax=0;
 for(const radius of W){
 const M=add(1n,mul(mul(radius,radius),inv(3n))),D=new Set([...Q,sub(M,radius),M,add(M,radius)]);
 if(D.size!==8)continue;
 const all=new Map();
 function enter(v){const id=v.join(',');if(id===S.join(',')||nk(v)===1n)return;if([...P,S].every(a=>D.has(dist(v,a))))all.set(id,v);}
 for(const z of Z)enter(z.v);
 for(const d of dirs.slice(3))for(const sign of [-1n,1n])enter(d.map(x=>mul(radius,mod(BigInt(x)*sign*inv(3n)))));
 const V=[...all.values()];poolMax=Math.max(poolMax,V.length);let largest=0;
 function clique(n,available){if(n>largest)largest=n;for(let j=0;j<available.length&&n+available.length-j>largest;j++){const v=available[j];clique(n+1,available.slice(j+1).filter(u=>D.has(dist(v,u))));}}
 clique(0,V);forced=Math.max(forced,7+largest);paletteCount++;
 }
 return {q:Q.length,candidates:Z.length,max:baseMax,visits,paletteCount,poolMax,forced,upper:Math.max(baseMax+3,forced)};}
 return {grade,p:String(p),k:String(k),w:String(w),exp};
}
const assert=require('node:assert/strict');
const {seeds,pk}=hexagonResearch(),F=hexQuadraticField();
const rows=seeds.filter(s=>s.D.length<=6&&s.v.some(c=>[...c.keys()].some(d=>Number(d)!==1))).map(s=>({seed:pk(s.v),...F.grade(s)}));
assert.equal(rows.length,9);assert.equal(rows.filter(r=>r.q===6&&r.max===10).length,4);assert.equal(rows.filter(r=>r.q===5&&r.max===13).length,5);
assert(rows.filter(r=>r.q===5).every(r=>r.upper<=16));
console.log(JSON.stringify({p:F.p,witness:F.w,rows},null,2));
