import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
function validatePhysical(A,W,t){
 const n=A.length,id=A.map((_,j)=>j);function check(X,r){
  if(r.ends){if(r.ends.length!==2)throw Error('two physical ends required');
   const S=X.map(v=>v.reduce((a,b)=>a+b,0n)),Y=r.ends.map((code,i)=>{const mask=Math.floor(code/(n+1)),p=code%(n+1);if(!Number.isSafeInteger(code)||code<0||mask>=1<<n||mask>>p&1)throw Error('bad physical code');
    const v=X[i],y=v.map((z,j)=>2n*z*BigInt(mask>>j&1));if(p<n)y[p]=S[i]-y.reduce((a,b)=>a+b,0n);if(y.reduce((a,b)=>a+b,0n)!==S[i]||y.some((t,j)=>t<0n||t>2n*v[j]))throw Error('infeasible physical half');return y;
   }),D=Y.map(y=>A.map(m=>y.reduce((s,z,i)=>s+((m>>i&1)?z:0n),0n))),q=(i,j)=>4n*S[i]*S[j]-25n*Y[i].reduce((s,t,k)=>s+t*D[j][k],0n);
   const a=q(0,0),b=q(1,1),c=q(0,1);if(a<0n||b<0n||c<0n&&c*c>a*b)throw Error('negative physical interpolation gap');return 1;
  }
  if(!r.left||!r.right)throw Error('both halves required');const m=middle(X,0,1);return check([X[0],m],r.left)+check([m,X[1]],r.right);
 }return check(W,t);
}
function makeHost(name){
  const id=Array.from({length:16},(_,j)=>j);
  if(name==='vega'){
    function edge(i,j){if(i>j)return edge(j,i);if(i===j)return false;if(j<8)return j-i>=3&&j-i<=5;if(i<8)return j<14&&(j-8)%3===Math.floor(i/3);if(j<14)return j-i===1||j-i===5;return i<14?(i-8)%2===j-14:i===14&&j===15;}
    return id.map(i=>id.reduce((m,j)=>m|(+edge(i,j)<<j),0));
  }
  const p=[0,1,2,3,4],cycle=i=>(1<<((i+1)%5))|(1<<((i+4)%5));
  const labels=[...p.map(i=>cycle(i)|(cycle(i)<<5)),...p.map(i=>cycle(i)|(1<<10)),992,417,834,676,360,720];
  return labels.map(a=>labels.reduce((m,b,j)=>m|(+(0===(a&b))<<j),0));
}
function automorphisms(A){
 const id=A.map((_,k)=>k),perm=id.map(()=>-1),maps=[];
 function rec(mask,taken){if(!mask){maps.push(perm.slice());return}
 let best=[],sel=-1;for(const i of id)if(mask>>i&1){const valid=id.filter(j=>!(taken>>j&1)&&bits(A[i])===bits(A[j])&&id.every(k=>perm[k]<0||((A[i]>>k)&1)===((A[j]>>perm[k])&1)));if(!valid.length)return;if(sel<0||valid.length<best.length){sel=i;best=valid}}
 for(const j of best){perm[sel]=j;rec(mask^(1<<sel),taken|(1<<j));perm[sel]=-1}}
 rec((1<<A.length)-1,0);return maps;
}
function bits(x){let n=0;for(;x;x&=x-1)n++;return n;}
function combinations(A,k){
 const seen=new Set(),out=[],gs=automorphisms(A);
 for(let e=1;e<1<<A.length;e++)if(bits(e)===k&&!seen.has(e)){
   out.push(e);for(const g of gs)seen.add(g.reduce((s,j,i)=>s|((e>>i&1)<<j),0));
 }return out;
}
function graphSets(A){
 const b=Array(1<<A.length).fill(false),all=[],maximal=[];b[0]=true;
 for(let m=1;m<b.length;m++){const j=31-Math.clz32(m&-m);if(b[m&(m-1)]&&!(A[j]&m)){b[m]=true;all.push(m);if(A.every((r,j)=>(m>>j&1)||(m&r)))maximal.push(m);}}
 return {b,all,maximal};
}
function domain(A,sets,mask,a=41,d=100){
 const groups=[((1<<A.length)-1)^mask,...A.map((_,i)=>1<<i).filter(m=>m&mask)].filter(g=>g),n=groups.length;
 const unit=groups.map((_,j)=>groups.map((_,k)=>BigInt(j===k)));
 const rows=[...new Map(sets.maximal.map(m=>{const r=groups.map(g=>BigInt(a*bits(g)-d*bits(g&m)));return [r.join(),r]})).values()];
 const calc=(r,v)=>r.reduce((s,x,i)=>s+x*v[i],0n),gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
 let rays=unit.map((x,j)=>({x,t:((1n<<BigInt(n))-1n)^(1n<<BigInt(j))}));
 for(const[k,r]of rows.entries()){
  const old=rays,b=1n<<BigInt(k+n),y=old.map(o=>calc(r,o.x));rays=[];
  for(const[i,o]of old.entries())if(y[i]>=0n)rays.push({x:o.x,t:o.t|(y[i]===0n?b:0n)});
  for(let i=0;i<old.length;i++)if(y[i]>0n)for(let j=0;j<old.length;j++)if(y[j]<0n){
   const face=old[i].t&old[j].t;if(old.some((o,s)=>s!==i&&s!==j&&(o.t&face)===face))continue;
   const x=old[i].x.map((v,k)=>y[i]*old[j].x[k]-y[j]*v),g=x.reduce(gcd,0n);rays.push({x:x.map(v=>v/g),t:face|b});
  }
 }
 const W=rays.map(o=>A.map((r,i)=>o.x[groups.findIndex(g=>(g>>i)&1)]));return {W,coords:rays.map(y=>y.x),rows:unit.concat(rows),groups};
}
function select(v,A,I,J,style){
 const id=A.map((_,i)=>i),sm=(w,m)=>w.reduce((s,z,j)=>s+z*(m>>j&1),0),S=v.reduce((s,z)=>s+z,0),y=id.map(i=>2*v[i]*(I>>i&1));let left=S-y.reduce((s,z)=>s+z,0);if(left<0)throw Error('initial class over half');
 const cmp=(a,b)=>{for(let j=0;j<a.length;j++)if(a[j]!==b[j])return a[j]-b[j];return 0};
 const rank=i=>{const c=sm(v,I&A[i]),d=sm(v,A[i]);return [[c,i],[c,-i],[c,d,i],[c,-d,-i],[4*c-d,c,i],[4*c+d,c,-i]][style]};
 function take(i){const z=Math.min(left,2*v[i]-y[i]);y[i]+=z;left-=z;}
 for(const i of id.filter(i=>J>>i&1).sort((i,j)=>cmp(rank(i),rank(j))))take(i);
 while(left){const i=id.filter(i=>y[i]<2*v[i]).sort((i,j)=>sm(y,A[i])-sm(y,A[j])||(style%2?j-i:i-j))[0];take(i);}
 if(y.some((z,i)=>!Number.isSafeInteger(z)||z>2*v[i]||z<0)||y.reduce((s,z)=>s+z,0)!==S)throw Error('invalid half');return y;
}
function exact(A,W,terms,cap=[1,50]){
 const id=A.map((_,i)=>i),S=W.map(v=>v.reduce((s,x)=>s+x,0n));
 const policies=terms.map(([I,J,style,z])=>{
  if(!Number.isInteger(I)||!Number.isInteger(J)||I<1||J<1||I>=(1<<A.length)||J>=(1<<A.length)||(I&J)||!id.every(i=>(!(I>>i&1)||!(A[i]&I))&&(!(J>>i&1)||!(A[i]&J))))throw Error('invalid independent pair');
  const w=BigInt(z);if(w<=0n)throw Error('nonpositive coefficient');const Y=W.map(v=>{if(v.some(x=>x>1000000000n))throw Error('position too large');return select(v.map(Number),A,I,J,style).map(BigInt)}),D=Y.map(y=>A.map(m=>y.reduce((s,x,i)=>s+((m>>i&1)?x:0n),0n)));return {w,Y,D};});
 const weight=policies.reduce((s,t)=>s+t.w,0n);if(weight<=0n)throw Error('zero weight');
 let high=[0n,1n],tests=0;for(let i=0;i<W.length;i++)for(let j=0;j<=i;j++){
  const y=policies.reduce((s,p)=>s+p.w*p.Y[i].reduce((t,z,k)=>t+z*p.D[j][k],0n),0n),q=8n*weight*S[i]*S[j];
  if(y*BigInt(cap[1])>q*BigInt(cap[0]))return null;
  if(y*high[1]>q*high[0])high=[y,q];tests++;
 }const gcd=(a,b)=>b?gcd(b,a%b):a;const d=gcd(...high);return {rays:W.length,terms:terms.length,controls:tests,max:high.map(x=>String(x/d))};
}function induced(A,m){const s=A.map((_,i)=>i).filter(k=>m>>k&1);return s.map(i=>s.reduce((q,k,j)=>q|((A[i]>>k&1)<<j),0));}
function graphKey(A){const deg=A.map(bits);return A.length+'/'+A.map((m,i)=>deg[i]+':'+deg.filter((_,j)=>m>>j&1).sort((a,b)=>a-b).join(',')).sort().join('/');}
function isomorphic(A,B){if(A.length!==B.length||graphKey(A)!==graphKey(B))return null;const p=A.map(()=>-1),id=p.map((_,i)=>i),da=A.map(bits),db=B.map(bits);function go(remaining,used){if(!remaining)return p.slice();let group,ind=-1;for(const i of id)if(remaining>>i&1){const g=id.filter(j=>!(used>>j&1)&&da[i]===db[j]&&p.every((v,k)=>v<0||((A[i]>>k)&1)===((B[j]>>v)&1)));if(!g.length)return null;if(!group||g.length<group.length){group=g;ind=i;}}
 for(const j of group){p[ind]=j;const z=go(remaining^(1<<ind),used|(1<<j));if(z)return z;p[ind]=-1;}return null;}return go((1<<A.length)-1,0);}function model(host){if(Number.isInteger(host)&&host>0&&host<=65535)return induced(makeHost('vega'),host);if(host!=='vega'&&host!=='marks')throw Error('unknown host');return makeHost(host);}function pairRepresentatives(A){const gs=automorphisms(A),top=(1<<A.length)-1,seen=new Set(),rep=[];for(let m=1;m<top;m++){if(seen.has(m))continue;rep.push(m);for(const g of gs){const x=g.reduce((a,j,i)=>a|((m>>i&1)<<j),0);seen.add(x);seen.add(top^x);}}return rep;}
function binaryDomain(A,sets,mask,a=41,d=100){
 const groups=[mask,((1<<A.length)-1)^mask],n=groups.length;
 const unit=groups.map((_,j)=>groups.map((_,k)=>BigInt(j===k)));
 const rows=[...new Map(sets.maximal.map(m=>{const r=groups.map(g=>BigInt(a*bits(g)-d*bits(g&m)));return [r.join(),r]})).values()];
 const calc=(r,v)=>r.reduce((s,x,i)=>s+x*v[i],0n),gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
 let rays=unit.map((x,j)=>({x,t:((1n<<BigInt(n))-1n)^(1n<<BigInt(j))}));
 for(const[k,r]of rows.entries()){
  const old=rays,b=1n<<BigInt(k+n),y=old.map(o=>calc(r,o.x));rays=[];
  for(const[i,o]of old.entries())if(y[i]>=0n)rays.push({x:o.x,t:o.t|(y[i]===0n?b:0n)});
  for(let i=0;i<old.length;i++)if(y[i]>0n)for(let j=0;j<old.length;j++)if(y[j]<0n){
   const face=old[i].t&old[j].t;if(old.some((o,s)=>s!==i&&s!==j&&(o.t&face)===face))continue;
   const x=old[i].x.map((v,k)=>y[i]*old[j].x[k]-y[j]*v),g=x.reduce(gcd,0n);rays.push({x:x.map(v=>v/g),t:face|b});
  }
 }
 const W=rays.map(o=>A.map((r,i)=>o.x[groups.findIndex(g=>(g>>i)&1)]));return {W,coords:rays.map(y=>y.x),rows:unit.concat(rows),groups};
}
function binarySafety(A,V,terms,cap=[1,50]) {
  if(!V.length)return {checks:0,negative:false};if(V.length>2)throw Error('binary cone has more than two extreme rays');
  const S=V.map(x=>x.reduce((a,b)=>a+b,0n)),Y=[],D=[],sz=V.length;
  const Q=V.map(()=>V.map(()=>0n));let sumW=0n;
  for(const [I,J,s,weight]of terms){const w=BigInt(weight),id=A.map((_,j)=>j);
   if(!Number.isInteger(I)||!Number.isInteger(J)||!Number.isInteger(s)||s<0||s>5||I<=0||J<=0||I>=(1<<A.length)||J>=(1<<A.length)||w<=0n||!id.every(i=>!(I>>i&1)||!(I&A[i]))||!id.every(i=>!(J>>i&1)||!(J&A[i]))||I&J)throw Error('invalid binary selectors');
   const y=V.map(v=>select(v.map(Number),A,I,J,s).map(BigInt)),d=y.map(y=>A.map(m=>y.reduce((a,x,i)=>a+(m>>i&1?x:0n),0n)));
   for(let i=0;i<sz;i++)for(let j=0;j<=i;j++)Q[i][j]-=w*BigInt(cap[1])*y[i].reduce((a,z,k)=>a+z*d[j][k],0n);sumW+=w;
  }
  if(!sumW)return null;for(let i=0;i<sz;i++)for(let j=0;j<=i;j++)Q[i][j]+=8n*sumW*BigInt(cap[0])*S[i]*S[j];
  if(Q.some((r,i)=>r[i]<0n))return null;const b=sz===2?Q[1][0]:0n;if(b<0n&&b*b>Q[0][0]*Q[1][1])return null;
  return {checks:sz*(sz+1)/2,negative:b<0n};
}
function binaryPolicies(A,sets){const id=A.map((_,k)=>k),P=[];for(const I of sets.maximal)for(const J of sets.all)if(!(I&J)&&id.every(i=>(I>>i&1)||(J>>i&1)||(A[i]&J)))P.push([I,J,0,1]);
 return P;}
function interval(A,sets,m) {
 const all=(1<<A.length)-1,other=all^m,p=bits(m),q=bits(other);let low=[0n,1n],high=[1n,1n];
 function cmp(a,b){const z=a[0]*b[1]-b[0]*a[1];return z<0n?-1:z>0n?1:0;}
 for(const I of sets.maximal){const a=bits(I&m),b=bits(I&other);
  const slope=BigInt(5*(a*q-b*p)),rhs=BigInt(2*p*q-5*b*p);
  if(slope===0n){if(rhs<0n)return [];continue;}
  if(slope>0n){const t=[rhs,slope];if(cmp(t,high)<0)high=t;}
  else {const t=[-rhs,-slope];if(cmp(t,low)>0)low=t;}
 }if(cmp(low,high)>0)return [];
 const ends=cmp(low,high)===0?[low]:[low,high],gcd=(a,b)=>b?gcd(b,a%b):a;
 return ends.map(([n,d])=>{const x=A.map((_,j)=>(m>>j&1)?n*BigInt(q):(d-n)*BigInt(p));const g=x.reduce(gcd,0n);return x.map(z=>z/g);});
}
function bi(A){const c=A.map(()=>-1);for(let i=0;i<A.length;i++)if(c[i]<0){let q=[i];c[i]=0;for(let t=0;t<q.length;t++){const j=q[t];for(let k=0;k<A.length;k++)if(A[j]>>k&1){if(c[k]===c[j])return false;if(c[k]===-1){c[k]=1-c[j];q.push(k);}}}}return true;}
function atlasHost(name){const A=makeHost(name),seen=new Map(),representatives=[];let bipartite=0;
 for(let m=1;m<65536;m++){const C=induced(A,m);if(bi(C)){bipartite++;continue;}const k=graphKey(C),s=seen.get(k)||[];const p=s.find(([_,B])=>isomorphic(C,B));if(!p){s.push([m,C]);seen.set(k,s);representatives.push(m);}}
 return {representatives,bipartite};}function facets(dom,F){
 const sets=[],seen=new Set();for(const [i,r]of dom.rows.entries()){
  const list=F.filter(k=>r.reduce((a,t,j)=>a+t*dom.coords[k][j],0n)===0n);if(!list.length||list.length===F.length||seen.has(list.join()))continue;
  seen.add(list.join());sets.push({i,list,set:new Set(list)});
 }return sets.filter(f=>!sets.some(g=>f.list.length<g.list.length&&f.list.every(u=>g.set.has(u))));
}
function middle(W,i,j){const a=W[i],b=W[j],S=a.reduce((s,x)=>s+x,0n),T=b.reduce((s,x)=>s+x,0n),m=a.map((z,k)=>z*T+b[k]*S),gcd=(a,b)=>b?gcd(b,a%b):a,d=m.reduce(gcd,0n);return m.map(x=>x/d);}

function verifyTree(A,D,tree,cap){
 const count={rays:D.W.length,leaves:0,pulled:0,splits:0,controls:0,terms:0,max:['0','1']};
 function check(W,t,F,P){
  if(!W.length){if(!t.empty||F===null||P.length)throw Error('invalid empty domain');return;}
  if(t.terms){const r=exact(A,W,t.terms,cap);if(!r)throw Error('unmet energy cap');count.leaves++;count.terms+=r.terms;count.controls+=r.controls;
   if(BigInt(r.max[0])*BigInt(count.max[1])>BigInt(count.max[0])*BigInt(r.max[1]))count.max=r.max;return;
  }
  if(t.split){const [i,j]=t.split;if(!Number.isInteger(i)||!Number.isInteger(j)||i===j||i<0||j<0||i>=W.length||j>=W.length)throw Error('invalid split');const m=middle(W,i,j),L=W.slice(),R=W.slice();L[i]=m;R[j]=m;count.splits++;check(L,t.L,null,null);check(R,t.R,null,null);return;}
  if(!F||!F.includes(t.pull))throw Error('nonphysical apex');const fs=facets(D,F).filter(f=>!f.set.has(t.pull));
  if(!fs.length||t.children.length!==fs.length||new Set(t.children.map(c=>c.r)).size!==fs.length)throw Error('incomplete facets');
  count.pulled++;for(const f of fs){const c=t.children.find(c=>c.r===f.i);if(!c)throw Error('uncovered opposing facet');
    check(P.concat(t.pull,f.list).map(k=>D.W[k]),c.tree,f.list,P.concat(t.pull));}
 }check(D.W,tree,D.W.map((_,k)=>k),[]);return count;
}function replayAll(host,packet){
 const atlas=atlasHost(host),A0=makeHost(host),fallback=new Map(packet.map(([m,x])=>[m,new Map(x)])),counters={labelled_masks:65536,bipartite_nonempty_masks:atlas.bipartite,nonbipartite_graph_types:atlas.representatives.length,partitions:0,empty:0,singletons:0,policies:0,mixed:0,split:0};
 if(fallback.size!==packet.length)throw Error('duplicate support');
 for(const mask of atlas.representatives){const A=induced(A0,mask),g=graphSets(A),pol=binaryPolicies(A,g),alternate=fallback.get(mask)||new Map();for(const m of pairRepresentatives(A)){
  counters.partitions++;const W=interval(A,g,m);if(!W.length){counters.empty++;continue;}if(W.length===1)counters.singletons++;const q=alternate.get(m);
  if(q){if(q.physical){const leaves=validatePhysical(A,W,q.physical);counters.physical_intervals=(counters.physical_intervals||0)+1;counters.physical_leaves=(counters.physical_leaves||0)+leaves;}else if(Array.isArray(q)){if(!binarySafety(A,W,q))throw Error('invalid fallback rational lottery');counters.mixed++;}else{const d=binaryDomain(A,g,m,2,5);verifyTree(A,d,q,[1,50]);counters.split++;}alternate.delete(m);continue;}
  if(!pol.some(p=>binarySafety(A,W,[p])))throw Error('unproved physical capacity interval '+host+','+mask+','+m);counters.policies++;
 }if(alternate.size)throw Error('unmatched partition');fallback.delete(mask);}
 if(fallback.size)throw Error('unmatched support');return counters;
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
const packet=JSON.parse(readFileSync(new URL('all-two-size-extra-policies.json',import.meta.url),'utf8'));console.log(JSON.stringify(Object.fromEntries(['vega','marks'].map(host=>[host,replayAll(host,packet[host])])),null,2));
}
