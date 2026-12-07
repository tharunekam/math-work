function signatures(key){return [3,2,1,0].map(i=>(key>>(4*i))&15);}
function rev(r){return [0,1,2,3].map(i=>r.reduce((m,s,j)=>m|(((s>>i&1)^1)<<j),0));}
function allBases(){const ids=Array.from({length:15},(_,i)=>i+1),rows=[0,1,2,3],bases=new Map([[0,[[[],[]]]]]);function choose(xs,k){if(!k)return [[]];const out=[];for(let i=0;i<=xs.length-k;i++)for(const t of choose(xs.slice(i+1),k-1))out.push([xs[i],...t]);return out;}
function det(x){if(x.length===0)return 1;return x[0].reduce((s,v,j)=>s+(j%2?-1:1)*v*det(x.slice(1).map(r=>r.filter((_,k)=>k!==j))),0);}
for(let k=1;k<=4;k++)for(const ix of choose(ids,k)){const vals=new Map();for(const rs of choose(rows,k)){const M=rs.map(r=>ix.map(h=>(h>>r)&1)),d=det(M);if(!d)continue;if(6%Math.abs(d)!==0)throw Error("unsupported positive basis denominator");const w=ix.map((_,j)=>6*det(M.map(a=>a.map((v,i)=>i===j?1:v)))/d);if(!w.every(n=>Number.isInteger(n)&&n>0&&n<=6))continue;if(!rows.every(r=>w.reduce((s,v,j)=>s+v*((ix[j]>>r)&1),0)<=6))continue;vals.set(w.join(","),[ix,w]);}if(vals.size)bases.set(ix.reduce((m,h)=>m|1<<(h-1),0),[...vals.values()]);}return bases;}

const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
function sum(x,m){let s=0;for(let i=0;m;m>>=1,i++)if(m&1)s+=x[i];return s;}
function root(n){const k=Math.ceil(Math.sqrt(n));if(k*k<n||(k>0&&(k-1)*(k-1)>=n))throw Error("bad integer root");return k;}
const basis=allBases();
function upperPacking(sig){let key=sig.reduce((m,x)=>m|1<<(x-1),0),val=0;for(let m=key;;m=(m-1)&key){for(const [,w]of basis.get(m)||[])val=Math.max(val,w.reduce((s,x)=>s+x,0));if(!m)break;}return val;}
function circuitSigns(sig){const out=new Map();for(let v=1;v<3125;v++){let x=v;const z=[];for(let i=0;i<5;i++){z.push(x%5-2);x=Math.floor(x/5);}if(!z.some(t=>t)||[0,1,2,3].some(r=>z.reduce((s,t,i)=>s+t*((sig[i]>>r)&1),0)))continue;const pairs=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)if(z[i]*z[j]>0)pairs.push(i*5+j);const k=pairs.join(",");out.set(k,pairs);}return [...out.values()];}
export function decision(core,a,b,dir,al,bl,D=120,prefix=""){
  if(!Number.isInteger(D/60)||!Number.isInteger(al*D/10)||!Number.isInteger(bl*D/10)||!/^[01]*$/.test(prefix))throw Error("bad scale");
  const B=signatures(core),A=rev(B),sig=[...A,a,...B,b],out=Array(10).fill(0),ids=[0,1,2,3,4,5,6,7,8,9],side=i=>i<5?0:1,opp=i=>i<5?992:31,marked=i=>i!==4&&i!==9;
  for(let i=0;i<5;i++)for(let j=0;j<5;j++){const isA=i<4&&j<4?((B[j]>>i)&1):i===4&&j<4?1-((a>>j)&1):i<4?((b>>i)&1):1-dir;if(isA)out[i]|=1<<(5+j);else out[j+5]|=1<<i;}
  const incoming=ids.map(i=>(opp(i)^out[i])&495),cap=[];
  for(const off of [0,5])for(let m=1;m<32;m++){const verts=ids.slice(0,5).filter(j=>m&(1<<j)),ub=D*upperPacking(verts.map(j=>sig[off+j]))/6;cap.push([m<<off,m===31?(off?bl:al)*D/10:0,m===31?Math.min(7*D/2,ub):ub]);}
  for(const i of ids)cap.push([out[i],marked(i)?0:D,marked(i)?D:5*D]);
  const faces=[],byName=new Map(),clauses=[];function face(i,j,k){const u=[i,j,k].sort((a,b)=>a-b),key=u.join(",");if(!byName.has(key)){byName.set(key,faces.length);faces.push({u,pair:i*10+j,mid:k,kind:side(i)});}return byName.get(key);}
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let t=5;t<10;t++)if((out[i]&~out[j])&(1<<t))for(let v=5;v<10;v++)if((out[j]&~out[i])&(1<<v)){const l=Math.min(t,v),r=Math.max(t,v);clauses.push([face(i,j,t),face(i,j,v),face(l,r,i),face(l,r,j)]);}
  for(const off of [0,5])for(const c of circuitSigns(sig.slice(off,off+5))){const pp=c.map(k=>(Math.floor(k/5)+off)*10+(k%5+off));clauses.push(faces.flatMap((x,j)=>pp.includes(x.pair)?[j]:[]));}
  for(const type of [0,1])clauses.push(faces.flatMap((x,j)=>x.kind===type?[j]:[]));
  const stats={nodes:0,depth:0,unary:0,linear:0,moment:0,cover:0};
  function visit(lo,hi,dep){stats.nodes++;stats.depth=Math.max(stats.depth,dep);
    for(let round=0;round<9;round++){let changed=false;for(const [mask,lower,upper]of cap){const l=sum(lo,mask),h=sum(hi,mask);if(l>upper||h<lower){stats.linear++;return;}for(const i of ids)if(mask&(1<<i)){const x=Math.max(lo[i],lower-h+hi[i]),y=Math.min(hi[i],upper-l+lo[i]);if(x>y){stats.linear++;return;}if(x!==lo[i]||y!==hi[i])changed=true;lo[i]=x;hi[i]=y;}}if(!changed)break;}
    const rl=ids.map(i=>marked(i)?Math.max(0,D-sum(hi,out[i])):0),rh=ids.map(i=>marked(i)?Math.min(D,D-sum(lo,out[i])):0);if(rh.some((v,i)=>v<rl[i])){stats.linear++;return;}
    const hl=rl.map((r,i)=>lo[i]*r),hh=rh.map((r,i)=>hi[i]*r),sides=[31,992],zl=sides.map(m=>sum(hl,m)),zh=sides.map(m=>Math.min(D*D/3,sum(hh,m))),d=ids.map(i=>lo[i]*rl[i]*rl[i]),dl=sides.map(m=>sum(d,m));
    if(zl[0]+zl[1]>=D*D/2||zl.some((z,k)=>3*dl[k]>(4*zh[k]-2*zl[1-k])*D)){stats.moment++;return;}
    const ml=ids.map(i=>Math.max(0,6*sum(hl,incoming[i])-3*rh[i]**2)),mu=ids.map(i=>6*Math.min(sum(hh,incoming[i]),zh[1-side(i)]-sum(hl,opp(i)^incoming[i]))-3*rl[i]**2);
    if(mu.some((u,i)=>u<ml[i])){stats.moment++;return;}
    const limits=[...mu,D**3-3*(dl[0]+dl[1]),(4*zh[1]-2*zl[0])*D-3*dl[1],(4*zh[0]-2*zl[1])*D-3*dl[0]];
    for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)if(side(i)===side(j)){const a=incoming[i],b=incoming[j],g=sum(hi,a&b),x=sum(hi,a&~b),y=sum(hi,b&~a);limits[13+10*i+j]=Math.min(3*(x+y),6*(root((g+x)*(g+y))-g));}
    const cost=faces.map(({u,pair,mid,kind})=>{const [i,j,k]=u,v=8*lo[i]*lo[j]*lo[k];return [[i,8*lo[j]*lo[k]],[j,8*lo[i]*lo[k]],[k,8*lo[i]*lo[j]],[10,v],[11+kind,v],[13+pair,8*lo[mid]]];});
    const allowed=cost.map(c=>c.every(([i,x])=>x<=limits[i])),pot=ids.map(()=>0),inc=ids.map(()=>[]);
    faces.forEach(({u},f)=>{if(!allowed[f])return;for(const i of u){const rest=u.filter(j=>j!==i);pot[i]+=8*hi[rest[0]]*hi[rest[1]];inc[i].push(f);}});
    if(pot.some((v,i)=>v<ml[i])){stats.moment++;return;}
    const cs=clauses.map(c=>c.filter(f=>allowed[f]));for(const i of ids)if(ml[i]>0)cs.push(inc[i]);const used=new Set();let effort=0;
    function cover(){if(++effort>100)return true;let best=null;for(const c of cs){if(c.some(x=>used.has(x)))continue;const opt=c.filter(f=>cost[f].every(([j,x])=>x<=limits[j]));if(!opt.length)return false;if(!best||opt.length<best.length)best=opt;}if(!best)return true;for(const f of best){used.add(f);for(const [j,x]of cost[f])limits[j]-=x;if(cover())return true;for(const [j,x]of cost[f])limits[j]+=x;used.delete(f);}return false;}
    if(!cover()){stats.cover++;return;}let ix=-1,w=1;for(const i of ids)if(hi[i]-lo[i]>w){w=hi[i]-lo[i];ix=i;}if(ix<0)throw Error("unresolved "+JSON.stringify({core,a,b,dir,al,bl,lo,hi}));const mid=Math.floor((hi[ix]+lo[ix])/2),l=hi.slice(),r=lo.slice();l[ix]=mid;r[ix]=mid;if(dep<prefix.length){stats.unary++;if(prefix[dep]==="0")visit(lo.slice(),l,dep+1);else visit(r,hi.slice(),dep+1);return;}visit(lo.slice(),l,dep+1);visit(r,hi.slice(),dep+1);}
  visit(ids.map(()=>0),ids.map(()=>D),0);if(2*(stats.linear+stats.moment+stats.cover)!==stats.nodes+1-stats.unary)throw Error("branch count");return stats;
}
