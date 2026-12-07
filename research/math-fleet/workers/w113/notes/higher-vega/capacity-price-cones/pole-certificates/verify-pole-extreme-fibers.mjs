import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
const dir=path.dirname(fileURLToPath(import.meta.url));
const read=n=>JSON.parse(fs.readFileSync(path.join(dir,n),'utf8'));
const regions=read('pole-fiber-certificate.json'),actual=read('pole-physical-skeleton-input.json'),aggregate=read('pole-aggregate-proof.json');
function assert(q,why){if(!q)throw Error(why);}


function physicalAdj(){function edge(i,j){if(i>j)return edge(j,i);if(i===j)return false;if(j<8)return j-i>=3&&j-i<=5;if(i<8)return j<14&&(j-8)%3===Math.floor(i/3);if(j<14)return j-i===1||j-i===5;return i<14?(i-8)%2===j-14:i===14&&j===15;}return Array.from({length:16},(_,i)=>Array.from({length:16},(_,j)=>j).reduce((s,j)=>s|(+edge(i,j)<<j),0));}
function blocks(p,adj){const n=p.sites.length,U=(1<<n)-1,b=x=>31-Math.clz32(x&-x),nb=p.sites.map(i=>p.sites.reduce((a,j,k)=>a|((adj[i]>>j&1)<<k),0)),ind=new Uint8Array(U+1),inds=[];ind[0]=1;for(let i=1;i<=U;i++)if(ind[i&(i-1)]&&!(nb[b(i)]&i)){ind[i]=1;inds.push(i)}const max=inds.filter(I=>p.sites.every((_,j)=>(I>>j&1)||(nb[j]&I))),Z=Array(n).fill(0),v=(f)=>Z.map((_,j)=>f(j)),w=(I,j)=>(I>>j)&1,base=Z.map((_,j)=>v(i=>+(i===j))).concat(max.map(I=>v(i=>2-5*w(I,i))));const owner=I=>max.filter(j=>j!==I).map(J=>v(k=>w(I,k)-w(J,k)));function choices(I,h,k){const map=new Map();for(let i=0;i<n;i++)if(!w(I,i)){let M=I&nb[i];map.set(M,(map.get(M)||0)|(1<<i))}return [...map].sort((a,b)=>b[1]-a[1]).map(([M,V])=>[V,v(i=>2*k*k*w(I,i)-100*h*h*w(M,i)-k*k+4*h*k),M]);}
function fail(I,allow){return inds.filter(J=>!(J&~allow)&&p.sites.every((_,j)=>!w(allow,j)||w(J,j)||(nb[j]&J))).map(J=>v(i=>1-2*w(I|J,i)));}
return {n,U,nb,inds,max,Z,base,owner,choices,fail};}
function nonnegativeDependence(rows,terms,need){
 const sum=rows[0].map(()=>0n), seen=new Set();
 for(const [i,s] of terms){assert(Number.isInteger(i)&&i>=0&&i<rows.length&&!seen.has(i),'row index');seen.add(i);
 const c=BigInt(s);assert(c>0n,'nonpositive coefficient');rows[i].forEach((v,j)=>{sum[j]+=c*BigInt(v);});}
 assert(seen.size>0&&sum.every(x=>x===0n)&&(need===undefined||seen.has(need)),'Farkas identity');
}
function exactPhysical(u,p){const B=blocks({sites:Array.from({length:16},(_,i)=>i)},physicalAdj()),I=27136,unit=B.base.slice(0,16),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),norm=q=>{const g=q.reduce(gcd,0)||1;return q.map(v=>v/g);},seen=new Set(),start=B.base.concat(B.owner(I),B.choices(I,1,10).map(([m,r])=>r.map(x=>m&u?x:-x)),B.fail(I,u)).map(norm).filter(q=>{if(seen.has(q.join()))return false;seen.add(q.join());return true;});
const keep=new Set(p.rows.map(r=>r.join())),groups=start.slice(16);assert(keep.size===p.rows.length&&p.rows.every(r=>groups.some(s=>s.join()===r.join())),'source rows');const removed=groups.filter(r=>!keep.has(r.join())),basis=p.rows.concat(unit);assert(p.dual.length===removed.length,'redundancy count');removed.forEach((r,i)=>nonnegativeDependence(basis.concat([r.map(v=>-v)]),p.dual[i],basis.length));return p.rows;}
function vHull(rows,opts={}){const n=rows[0].length,g=(a,b)=>{while(b)[a,b]=[b,a%b];return Math.abs(a)},dot=(r,w)=>r.reduce((t,v,j)=>t+v*w[j],0),ones=0xffffffff;
const idx=Array.from({length:n},(_,j)=>j),mask=(1<<n)-1,bitcnt=a=>{a-=a>>>1&0x55555555;a=(a&0x33333333)+(a>>>2&0x33333333);return (a+(a>>>4)&0x0f0f0f0f)*0x01010101>>>24;};
let V=idx.map(j=>({w:idx.map(i=>+(i===j)),lo:mask^(1<<j),hi:0})),pending=rows.map((r,j)=>({r,j})),hist=[];
for(let step=0;pending.length;step++){let best=Infinity,m=-1,vals;
 for(let i=0;i<pending.length;i++){const h=pending[i],dv=V.map(v=>dot(h.r,v.w));let p=0,a=0;for(const v of dv){if(v>0)p++;else if(v<0)a++;}const rank=a===0?-10000:(p*a-a*3);if(rank<best){m=i;best=rank;vals=dv;}}
 const [{r,j}]=pending.splice(m,1),P=[],N=[],O=[],f=step+n,lo=f<32?1<<f:0,hi=f<32?0:1<<(f-32);
 for(let l=0;l<V.length;l++)if(vals[l]>0)P.push(l);else if(vals[l]<0)N.push(l);else O.push(l);
 if(P.length+N.length===0){continue;}const more=[],seen=new Set();
 for(const a of P){const A=V[a];for(const b of N){const B=V[b],l=A.lo&B.lo,h=A.hi&B.hi;if(bitcnt(l)+bitcnt(h)<n-2)continue;
 let adjacent=true;for(let k=0;k<V.length;k++)if(k!==a&&k!==b&&(V[k].lo&l)===l&&(V[k].hi&h)===h){adjacent=false;break;}if(!adjacent)continue;
 let w=A.w.map((x,i)=>-vals[b]*x+vals[a]*B.w[i]);if(!w.every(Number.isSafeInteger))throw Error('overflow');const d=w.reduce(g,0);w=w.map(x=>x/d);const key=w.join();if(seen.has(key))continue;seen.add(key);more.push({w,lo:l|lo,hi:h|hi});}}
 for(const i of O){V[i].lo|=lo;V[i].hi|=hi;}V=P.concat(O).map(i=>V[i]).concat(more);hist.push([j,V.length]);if(V.length>(opts.cap||30000))throw Error('v cap '+JSON.stringify(hist));}
return {n,count:V.length,hist,V:V.map(v=>v.w)};}
function poleWitness(w,adj){const n=w.length,W=w.reduce((s,x)=>s+x,0),wt=Array(256).fill(0),e=Array(256).fill(0),L=Array.from({length:8},()=>Array(256).fill(0));for(let S=1;S<256;S++){const bit=S&-S,j=31-Math.clz32(bit),T=S^bit;wt[S]=wt[T]+w[j];e[S]=e[T]+w[j]*L[j][T];for(let i=0;i<8;i++)L[i][S]=L[i][T]+((adj[i]>>j&1)?w[j]:0);}
 let best=Infinity,arg=null;for(const I of [27136,38144]){let A=0;const r=Array(8).fill(0),v=Array(256).fill(0);for(let k=8;k<16;k++)if(I>>k&1){A+=w[k];for(let i=0;i<8;i++)if(adj[i]>>k&1)r[i]+=w[k];}for(let S=0;S<256;S++){if(S){const bit=S&-S,j=31-Math.clz32(bit);v[S]=v[S^bit]+w[j]*r[j];}const m=W-2*(A+wt[S]);if(m<0)continue;const base=4*(e[S]+v[S]);if(base>=best)continue;if(m===0){best=base;arg=[I,S,-1,0];continue;}for(let j=0;j<8;j++)if(!(S>>j&1)&&2*w[j]>=m){const q=base+2*m*(r[j]+L[j][S]);if(q<best){best=q;arg=[I,S,j,m];}}}}
 if(!arg||!Number.isSafeInteger(best))throw Error('bad half');return {arg,best,W,pass:25*best<=2*W*W,gap:2*W*W-25*best};}
function witnessData(w,adj){const h=poleWitness(w,adj),[I,S,j,m]=h.arg,z=w.map((v,k)=>( (I|S)>>k&1)?2*v:k===j?m:0),az=z.map((_,i)=>z.reduce((s,v,k)=>s+((adj[i]>>k&1)?v:0),0));const E=z.reduce((s,x,i)=>s+x*az[i],0)/2;if(E!==h.best||z.reduce((s,x)=>s+x,0)!==h.W||z.some((v,i)=>v<0||v>2*w[i]))throw Error('source verification');return {w,z,az,W:h.W,D:h.gap,arg:h.arg};}

function poleOrderList(adj){const list=[],seen=new Set(),add=r=>{const k=r.join();if(!seen.has(k)){seen.add(k);list.push(r);}};for(let i=0;i<8;i++)for(const step of [1,3,5,7])add(Array.from({length:8},(_,j)=>(i+step*j)%8));const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]],groups=[[0,1,2],[3,4,5],[6,7]];for(const p of perms)for(let m=0;m<8;m++)add(p.flatMap(i=>m>>i&1?groups[i].slice().reverse():groups[i]));
for(let m=1;m<256;m++){const ix=Array.from({length:8},(_,i)=>i).filter(i=>m>>i&1);if(ix.length!==3||ix.some(i=>adj[i]&m))continue;for(const rev of [false,true]){const rest=Array.from({length:8},(_,i)=>i).filter(i=>!(m>>i&1));add((rev?ix.slice().reverse():ix).concat(rest));}}return list;}
function physicalOrder(w,I,order){const W=w.reduce((a,b)=>a+b,0),z=w.map((v,j)=>(I>>j&1)?2*v:0);let d=W-z.reduce((a,b)=>a+b,0);for(const j of order){const x=Math.min(d,2*w[j]);z[j]=x;d-=x;}if(d!==0||z.some((v,i)=>v<0||v>2*w[i])||z.reduce((a,b)=>a+b,0)!==W)throw Error('infeasible order half');return z;}

function fiberVerify(V,ids,msg,adj,ord,search=false){const w=ids.map(i=>V[i]),W=w.map(v=>v.reduce((a,b)=>a+b,0)),labs=msg.map(x=>x[0]),weights=msg.map(x=>x[1]),rows=[],tables=labs.map(k=>w.map(v=>k<0?witnessData(v,adj).z:physicalOrder(v,k%2?38144:27136,ord[k>>1]))),adjTables=tables.map(t=>t.map(z=>z.map((_,j)=>z.reduce((s,x,l)=>s+((adj[j]>>l&1)?x:0),0))));
for(let i=0;i<ids.length;i++)for(let j=0;j<=i;j++){const row=labs.map((tag,u)=>4*W[i]*W[j]-25*tables[u][i].reduce((s,v,h)=>s+v*adjTables[u][j][h],0));if(!row.every(Number.isSafeInteger))throw Error('numeric range');rows.push(row);}
function valid(v){return v.every(x=>Number.isSafeInteger(x)&&x>0)&&rows.every(r=>{let sum=0,abs=0;for(let k=0;k<r.length;k++){const t=r[k]*v[k];abs+=Math.abs(t);sum+=t;}return Number.isSafeInteger(abs)?sum>=0:r.reduce((s,z,i)=>s+BigInt(z)*BigInt(v[i]),0n)>=0n;});}
if(!valid(weights))throw Error("invalid positive projection");return true;
}
function primitives(w){const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),g=w.reduce(gcd,0)||1;return w.map(z=>z/g);}
function rankMod(rows){const p=1009,base=new Map();for(const row of rows){const r=row.map(x=>(x%p+p)%p);for(let j=0;j<r.length;j++)if(r[j]){if(base.has(j)){const s=base.get(j),a=r[j];for(let i=j;i<r.length;i++)r[i]=(r[i]-a*s[i])%p;}else{let e=1,b=r[j];for(let k=p-2;k;k>>=1,b=b*b%p)if(k&1)e=e*b%p;for(let i=j;i<r.length;i++)r[i]=r[i]*e%p;base.set(j,r);break;}}}return base.size;}
function project(x,kind){const T=[x[0]+x[1]+x[2],x[3]+x[4]+x[5],x[6]+x[7]];
return primitives(kind==='joint'?T.concat(x.slice(8)):T.concat(x[11],x[9],x[13],x[9]+x[11]+x[13]+x[14],x[8]+x[10]+x[12]+x[15]));}
function verifyRegion(c){const U=c.U,P=actual.find(t=>t.u===U),A=aggregate.find(t=>t.U===U),V=vHull(exactPhysical(U,P),{cap:60000}).V,G=physicalAdj(),ord=poleOrderList(G),results={};
for(const kind of ['joint','owner']){const constraints=kind==='joint'?A.rows:c.owner_rows,ext=vHull(constraints).V,lookup=new Map(ext.map((x,i)=>[x.join(),i])),ids=ext.map(()=>[]),cert=c[kind];
assert(cert.length===ext.length,'certificate coverage');for(let i=0;i<V.length;i++){const v=project(V[i],kind);assert(constraints.every(q=>q.reduce((a,x,j)=>a+x*v[j],0)>=0),'outer implication');const k=lookup.get(v.join());if(k!==undefined)ids[k].push(i);}
assert(ids.every(x=>x.length>0),'every projected extreme ray has a physical lift');let control=0,rankLower=0;for(let k=0;k<ext.length;k++){fiberVerify(V,ids[k],cert[k],G,ord,false);control+=ids[k].length*(1+ids[k].length)/2;rankLower=Math.max(rankLower,rankMod(ids[k].map(i=>V[i]))-1);}
results[kind]={extreme_fibers:ext.length,strictly_mixed_certificates:cert.filter(x=>x.length>1).length,polarized_checks:control,largest_ray_count:Math.max(...ids.map(x=>x.length)),maximum_dimension_lower_bound:rankLower};}return {U,...results};}
export { poleOrderList, physicalOrder, rankMod };
if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  console.log(JSON.stringify(regions.map(verifyRegion), null, 2));
}
