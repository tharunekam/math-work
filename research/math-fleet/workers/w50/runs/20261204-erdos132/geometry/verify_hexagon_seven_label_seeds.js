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
const assert=require('node:assert/strict'),h=hexagonResearch(),groups=h.seeds.filter(z=>z.v.some(c=>[...c.keys()].some(k=>k!==1))),runs=groups.filter(z=>z.D.length>=7).map(h.grade);assert.equal(groups.reduce((s,z)=>s+z.members.size,0),126);assert.equal(groups.length,15);assert.equal(runs.length,6);assert(runs.every(r=>r.max===9));console.log(JSON.stringify({groups:groups.map(z=>[h.pk(z.v),z.D.length,z.members.size]),runs}));
