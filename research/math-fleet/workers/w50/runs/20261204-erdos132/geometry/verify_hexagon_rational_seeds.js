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
 const seeds=new Map();function seed(v){if(v.some(c=>[...c.keys()].some(k=>k!==1))||key(nk(v))==='1/1*1'||pk(v)===pk(origin))return;const spokes=P.map(x=>dist(v,x)),known=new Map(O.map(q=>[key(rat(q)),q]));for(const sp of spokes)known.set(key(sp),sp.get(1)||R(0));if(known.size<=8)seeds.set(pk(v),{v,known:[...known.values()]});}
 circles(O,seed);axes(O,seed);
 function grade(seed){const K=new Set(seed.known.map(q=>key(rat(q)))),pool=new Map();
 function record(v){const id=pk(v);if(key(nk(v))==='1/1*1'||id===pk(seed.v)||pool.has(id))return;const spokes=P.map(x=>key(dist(v,x))),w=key(dist(seed.v,v));if(new Set([...K,...spokes,w]).size>8)return;pool.set(id,{v,spokes});}
 circles(seed.known,record);axes(seed.known,record);
 const V=[{v:seed.v,spokes:P.map(x=>key(dist(seed.v,x)))},...pool.values()],I=new Map(),idx=v=>{if(!I.has(v))I.set(v,I.size);return I.get(v);},sp=V.map(v=>v.spokes.map(idx)),ed=V.map((x,i)=>V.slice(0,i).map(y=>idx(key(dist(x.v,y.v))))),base=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)base.push(idx(key(dist(P[i],P[j]))));
 const cnt=Array(I.size).fill(0);let used=0,best=0,nodes=0,minRare=Infinity,bad=0,hist={};const push=j=>{if(!cnt[j]++)used++;},pop=j=>{if(!--cnt[j])used--;};base.forEach(push);sp[0].forEach(push);
 function dfs(i,S){nodes++;const n=6+S.length;best=Math.max(best,n);if(n>=17){const r=cnt.filter(x=>x>0&&x<=n).length;minRare=Math.min(minRare,r);if(r<2)bad++;hist[n+'/'+r]=(hist[n+'/'+r]||0)+1;}
 for(let j=i;j<V.length;j++){const z=[...sp[j],...S.map(k=>ed[j][k])];z.forEach(push);if(used<=8)dfs(j+1,[...S,j]);z.forEach(pop);}}
 dfs(1,[0]);return {seed:pk(seed.v),known:seed.known,pool:V.length,max:best,nodes,minRare:minRare===Infinity?null:minRare,bad,hist};
 }
 return {seeds:[...seeds.values()],grade,pk};
}
const assert=require('node:assert/strict'),h=hexagonResearch(),seen=new Set(),results=[];for(const q of h.seeds){const k=q.known.map(x=>x.join('/')).sort().join(',');if(seen.has(k))continue;seen.add(k);results.push(h.grade(q));}assert.deepEqual(results.map(z=>[z.max,z.minRare,z.bad]),[[19,4,0],[19,4,0],[19,4,0],[19,4,0]]);console.log(JSON.stringify(results));
