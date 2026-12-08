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
 if(pk(seed.v)==='1/1*1;1/1*1'){
 for(const dir of [[1,0],[0,1],[-1,1],[1,1],[-1,2],[-2,1]]){
 const D=rNorm(dir),q=[1,1],dot2=(v,p)=>2*v[0]*p[0]+v[0]*p[1]+v[1]*p[0]+2*v[1]*p[1];
 const U=dot2(dir,q);for(const r of seed.known){const delta=rs(R(U*U),rn(rs(R(3),r),4*D));if(delta[0]<0)continue;
 const rt=sqrt(delta);for(const sign of [1,-1]){const t=mul(add(rat(R(U)),mul(rt,rat(R(sign)))),rat(R(1,2*D)));record(dir.map(x=>mul(t,rat(R(x)))));}}
 for(const c of A){const den=U-dot2(dir,c);if(den)record(dir.map(x=>rat(R(2*x,den))));}
 }}

 const V=[{v:seed.v,spokes:P.map(x=>key(dist(seed.v,x)))},...pool.values()],I=new Map(),idx=v=>{if(!I.has(v))I.set(v,I.size);return I.get(v);},sp=V.map(v=>v.spokes.map(idx)),ed=V.map((x,i)=>V.slice(0,i).map(y=>idx(key(dist(x.v,y.v))))),base=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)base.push(idx(key(dist(P[i],P[j]))));
 const cnt=Array(I.size).fill(0);let used=0,best=0,nodes=0,minRare=Infinity,bad=0,hist={};const push=j=>{if(!cnt[j]++)used++;},pop=j=>{if(!--cnt[j])used--;};base.forEach(push);sp[0].forEach(push);
 let scarce=0,rareSets=new Set();function dfs(i,S){nodes++;if(6+S.length>=16){const exc=[...I].filter(([v,j])=>cnt[j]>0&&!K.has(v)).map(v=>v[0]).sort();if(exc.length<2)scarce++;else rareSets.add(JSON.stringify(exc));}const n=6+S.length;best=Math.max(best,n);if(n>=17){const r=cnt.filter(x=>x>0&&x<=n).length;minRare=Math.min(minRare,r);if(r<2)bad++;hist[n+'/'+r]=(hist[n+'/'+r]||0)+1;}
 for(let j=i;j<V.length;j++){const z=[...sp[j],...S.map(k=>ed[j][k])];z.forEach(push);if(used<=8)dfs(j+1,[...S,j]);z.forEach(pop);}}
 dfs(1,[0]);let freeGrades=[];
 if(pk(seed.v)==='1/1*1;1/1*1'){
 const W=new Map(),save=x=>{if(x.size)W.set(key(x),x);};
 const kVals=[1,3,4];
 for(const k of kVals){for(const r of seed.known){const a=sqrt(rm(R(3,k),r));save(a);save(sub(zer(),a));}for(const o of [1,3])for(const a of [-2,-1,0,1,2]){if(k===1){if(a)save(rat(R(-o,a)));continue;}const d=sqrt(R(9*a*a+12*o*(k-1)));for(const sign of [1,-1])save(mul(add(rat(R(3*a)),mul(d,rat(R(sign)))),rat(R(1,2*(k-1)))));}}
 for(const c of [R(2),R(-2),R(1,2),R(-1,2)])for(const a of [-1,0,1])for(const b of [-1,0,1])save(rat(rm(rn(rs(rn(c,b),R(a)),3),rv(rs(R(1),rr(c))))));
 for(const text of rareSets){const l=JSON.parse(text);if(!['9/1*1','12/1*1','13/1*1'].every(x=>l.includes(x)))throw Error("single-free terminal palette");}
 for(const a of [9,12,13])for(const b of [9,12,13])if(a!==b)for(const v of [0,2,-2])for(let u=-4;u<=4;u++)if(u)save(rat(R(a-b-v,u)));
 if(scarce)throw Error('one-free case below two fresh labels');
 const dirs=[[1,1],[-1,2],[-2,1],[-1,-1],[1,-2],[2,-1]],unique=new Set();
 for(const w of W.values()){const M=add(rat(R(1)),mul(mul(w,w),rat(R(1,3))));
 for(const d of [-2,-1,1,2]){const F=[M,add(M,w),sub(M,w),add(add(M,rat(R(2))),mul(w,rat(R(-d))))],C=new Set([...K,...F.map(key)]),id=[...C].sort().join('|');if(C.size!==8||unique.has(id))continue;unique.add(id);
 const rows=V.filter(z=>z.spokes.every(c=>C.has(c))).map(z=>z.v);const free=new Set(),Z=new Set(rows.map(pk));
 for(const A of F)for(const B of F)if(key(A)!==key(B)){const z=sub(A,B);for(const v of dirs){const point=v.map(k=>mul(z,rat(R(k,3)))),h=pk(point);
 if(Z.has(h)||key(nk(point))===key(rat(R(1))))continue;const vals=[...P,seed.v].map(p=>key(dist(p,point)));if(vals.some(c=>K.has(c)||!C.has(c)))continue;free.add(h);Z.add(h);rows.push(point);}}
 if(!free.size)continue;const edges=rows.map((x,i)=>rows.slice(0,i).map(y=>key(dist(x,y))));let maximum=0;
 function visit(S,opts){if(S.some(v=>free.has(pk(rows[v]))))maximum=Math.max(maximum,6+S.length);
 for(let i=0;i<opts.length;i++){const t=opts[i];visit([...S,t],opts.slice(i+1).filter(j=>C.has(edges[j][t])));}}
 if(pk(rows[0])!==pk(seed.v))throw Error('lost prescribed seed');visit([0],rows.map((x,i)=>i).filter(i=>i&&C.has(edges[i][0])));freeGrades.push({w:key(w),d,maximum});
 }}}
 return {freeGrades,seed:pk(seed.v),known:seed.known,pool:V.length,max:best,nodes,scarce,largePalettes:[...rareSets].map(JSON.parse),minRare:minRare===Infinity?null:minRare,bad,hist};
 }
 return {seeds:[...seeds.values()],grade,pk};
}
const assert=require('node:assert/strict'),h=hexagonResearch(),z=h.grade(h.seeds.find(v=>h.pk(v.v)==='1/1*1;1/1*1'));assert.equal(z.scarce,0);assert.equal(z.freeGrades.length,127);assert.equal(Math.max(...z.freeGrades.map(q=>q.maximum)),16);assert.equal(z.max,19);assert.equal(z.minRare,4);console.log(JSON.stringify(z));
