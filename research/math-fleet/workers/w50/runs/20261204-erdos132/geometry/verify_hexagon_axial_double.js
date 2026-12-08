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
 let scarce=0,rareSets=new Set();function dfs(i,S){nodes++;if(6+S.length>=16){const exc=[...I].filter(([v,j])=>cnt[j]>0&&!K.has(v)).map(v=>v[0]).sort();if(exc.length<2)scarce++;else rareSets.add(JSON.stringify(exc));}const n=6+S.length;best=Math.max(best,n);if(n>=17){const r=cnt.filter(x=>x>0&&x<=n).length;minRare=Math.min(minRare,r);if(r<2)bad++;hist[n+'/'+r]=(hist[n+'/'+r]||0)+1;}
 for(let j=i;j<V.length;j++){const z=[...sp[j],...S.map(k=>ed[j][k])];z.forEach(push);if(used<=8)dfs(j+1,[...S,j]);z.forEach(pop);}}
 dfs(1,[0]);
 let freeCases=[];
 if(K.size===5&&pk(seed.v)==='2/1*1;0'){
 const wValues=new Map(),save=w=>{if(w.size)wValues.set(key(w),w);};
 for(const k of [1,3,4]){
 for(const r of seed.known){const w=sqrt(rm(R(3,k),r));save(w);save(sub(zer(),w));}
 for(const b of [-1,0,1]){if(k===1){if(b)save(rat(R(-1,b)));continue;}
 const q=sqrt(R(9*b*b+12*(k-1)));for(const z of [q,sub(zer(),q)])save(mul(add(rat(R(3*b)),z),rat(R(1,2*(k-1)))));}}
 const parse=t=>{const v=new Map();if(t==='0')return v;for(const c of t.split('+')){const [r,d]=c.split('*');v.set(Number(d),r.split('/').map(Number));}return v;};
 for(const text of rareSets){const [a,b]=JSON.parse(text).map(parse);for(const i of [-1,0,1])for(const j of [-1,0,1])if(i!==j)save(mul(sub(a,b),rat(R(1,i-j))));}
 for(const w of wValues.values()){
 const M=add(rat(R(1)),mul(mul(w,w),rat(R(1,3)))),colors=new Set([...K,key(M),key(sub(M,w)),key(add(M,w))]);if(colors.size!==8)continue;
 const free=[[1,1],[-1,2],[-2,1],[-1,-1],[1,-2],[2,-1]].map(d=>d.map(x=>mul(w,rat(R(x,3))))).filter(r=>key(nk(r))!==key(rat(R(1)))&&P.every(p=>!K.has(key(dist(r,p)))));
 if(!free.length)continue;const Z=V.map(z=>z.v).filter(z=>P.every(p=>colors.has(key(dist(z,p)))));const mark=new Set(free.map(pk));
 for(const v of free)if(!Z.some(z=>pk(v)===pk(z)))Z.push(v);
 const ds=Z.map((a,i)=>Z.slice(0,i).map(b=>key(dist(a,b)))),ps=Z.map(a=>P.map(p=>key(dist(a,p))));
 let maximum=0,bad=0,min=99;
 function visit(S,opts){if(S.some(i=>mark.has(pk(Z[i])))){const n=6+S.length;maximum=Math.max(maximum,n);if(n>=17){const tally=new Map([...colors].map(k=>[k,0])),inc=k=>tally.set(k,tally.get(k)+1);for(let a=0;a<6;a++)for(let b=0;b<a;b++)inc(key(dist(P[a],P[b])));S.forEach(i=>ps[i].forEach(inc));for(const [j,a] of S.entries())for(const b of S.slice(0,j))inc(ds[a][b]);const rare=[...tally.values()].filter(x=>x>0&&x<=n).length;min=Math.min(min,rare);if(rare<2)bad++;}}
 for(let j=0;j<opts.length;j++){const a=opts[j];visit([...S,a],opts.slice(j+1).filter(b=>colors.has(ds[b][a])));}}
 if(pk(Z[0])!==pk(seed.v))throw Error('lost seed');visit([0],Z.map((_,i)=>i).filter(i=>i>0&&colors.has(ds[i][0])));freeCases.push({w:key(w),maximum,bad,min});}
 }
 return {freeCases,seed:pk(seed.v),known:seed.known,pool:V.length,max:best,nodes,scarce,largePalettes:[...rareSets].map(JSON.parse),minRare:minRare===Infinity?null:minRare,bad,hist};
 }
 return {seeds:[...seeds.values()],grade,pk};
}
const assert=require("node:assert/strict"),h=hexagonResearch(),q=h.grade(h.seeds.find(v=>h.pk(v.v)==="2/1*1;0"));assert.equal(q.scarce,0);assert.equal(q.freeCases.length,32);assert.equal(Math.max(...q.freeCases.map(v=>v.maximum)),13);assert.equal(q.max,19);assert.equal(q.minRare,4);console.log(JSON.stringify(q));
