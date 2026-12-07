import assert from 'node:assert/strict';
function shapes22(){
const F=(1<<10)-1;let fam=[[{a:[],m:0}]];for(let n=1;n<=4;n++){const pool=[],a=[0];function go(i,m){if(a.length===n){const z=a.map(s=>a.map(x=>(x-s+22)%22).sort((u,v)=>u-v)).sort((p,q)=>{for(let j=0;j<p.length;j++)if(p[j]!==q[j])return p[j]-q[j];return 0;})[0];if(z.join(',')===a.join(','))pool.push({a:a.slice(),m});return;}for(let x=i;x<=22-(n-a.length);x++){let p=m,ok=true;for(const y of a){let d=Math.min(x-y,22-x+y);let k=1<<(d-1);if(d===11||p&k){ok=false;break;}p|=k;}if(ok){a.push(x);go(x+1,p);a.pop();}}}go(1,0);fam.push(pool);}return fam;}
function C22configs(f){const m=[],P=[];for(const Q of f[4]){const ds=f[2].filter(p=>!(p.m&Q.m)).map(p=>p.a[1]);if(ds.length!==4)throw Error('four');for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++)if(i!==j&&i!==k&&j!==k){const l=6-i-j-k;m.push({q:Q.a,star:ds[i],d:[ds[j],ds[k],ds[l]]});}}return m;}
function pair22(X,Y,half=true){
 const F=((1<<22)-1)^1^(1<<11),types=[[X.q,[0,Y.star]],...X.d.map((d,i)=>[[0,d],[0,Y.d[i]]])],opts=[];
 for(let i=0;i<4;i++){const [A,B]=types[i],n=A.length*B.length;let m=0;for(let a of A)for(let b of B){let p=1<<((b-a+22)%22);if(m&p)return[];m|=p;}
 let allowed=[];for(let h=0;h<(half&&i===0?11:22);h++){if(!(m&~F))allowed.push([h,m]);m=((m<<1)&((1<<22)-1))|(m>>21);}if(!allowed.length)return[];opts.push(allowed);}
 const out=[],last=new Map;for(const [h,m]of opts[3]){if(!last.has(m))last.set(m,[]);last.get(m).push(h);}for(let [i,p]of opts[0])for(let [j,q]of opts[1])if(!(p&q))for(let[k,r]of opts[2])if(!((p|q)&r)){const z=last.get(F^p^q^r);if(z)for(const l of z)out.push([i,j,k,l]);}
 return out;
}
function configGroup22(V){const key=q=>[q.q.join('.'),q.star,q.d.join('.')].join('/'),idx=new Map(V.map((p,i)=>[key(p),i])),U=[1,3,5,7,9,13,15,17,19,21],G=[],perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];for(const u of U){const norm=(a)=>{const b=a.map(x=>u*x%22);return b.map(z=>b.map(y=>(y-z+22)%22).sort((i,j)=>i-j)).sort((p,q)=>{for(let j=0;j<p.length;j++)if(p[j]!==q[j])return p[j]-q[j];return 0;})[0]},dif=a=>Math.min(u*a%22,22-u*a%22);for(const perm of perms)G.push(V.map(x=>idx.get(key({q:norm(x.q),star:dif(x.star),d:perm.map(i=>dif(x.d[i]))}))));}const seen=new Set,R=[];for(let i=0;i<V.length;i++)if(!seen.has(i)){R.push(i);for(const g of G)seen.add(g[i]);}if(seen.size!==V.length||G.some(g=>g.includes(undefined)))throw Error();return{G,R};}
const profiles=C22configs(shapes22());
const {G,R}=configGroup22(profiles);
assert.equal(R.length,32);
const out=profiles.map(()=>new Set());
let normalized=0;for(const i of R)for(let j=0;j<profiles.length;j++)if(pair22(profiles[i],profiles[j]).length){
 normalized++;for(const g of G)out[g[i]].add(g[j]);
}
let cycles=0;for(let i=0;i<out.length;i++)for(const j of out[i])for(const k of out[j])if(out[k].has(i))cycles++;
const arcs=out.reduce((a,s)=>a+s.size,0);assert.equal(normalized,94);assert.equal(arcs,5640);assert.equal(cycles,0);
console.log(JSON.stringify({profileCount:profiles.length,normalizedSources:R.length,normalizedArcs:normalized,arcs,cycles}));
