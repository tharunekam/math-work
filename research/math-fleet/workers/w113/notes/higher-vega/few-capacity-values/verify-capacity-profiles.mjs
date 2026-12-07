import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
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
 if(!Number.isInteger(style)||style<0||style>5||y.some((z,i)=>!Number.isSafeInteger(z)||z>2*v[i]||z<0)||y.reduce((s,z)=>s+z,0)!==S)throw Error('invalid half');return y;
}
function exact(A,W,terms,cap=[1,50]){
 const id=A.map((_,i)=>i),S=W.map(v=>v.reduce((s,x)=>s+x,0n));
 const policies=terms.map(([I,J,style,z])=>{
  if(!Number.isInteger(I)||!Number.isInteger(J)||!Number.isInteger(style)||style<0||style>5||I<1||J<1||I>=(1<<A.length)||J>=(1<<A.length)||(I&J)||!id.every(i=>(!(I>>i&1)||!(A[i]&I))&&(!(J>>i&1)||!(A[i]&J))))throw Error('invalid independent pair');
  const w=BigInt(z);if(w<=0n)throw Error('nonpositive coefficient');const Y=W.map(v=>{if(v.some(x=>x>1000000000n))throw Error('position too large');return select(v.map(Number),A,I,J,style).map(BigInt)}),D=Y.map(y=>A.map(m=>y.reduce((s,x,i)=>s+((m>>i&1)?x:0n),0n)));return {w,Y,D};});
 const weight=policies.reduce((s,t)=>s+t.w,0n);if(weight<=0n)throw Error('zero weight');
 let high=[0n,1n],tests=0;for(let i=0;i<W.length;i++)for(let j=0;j<=i;j++){
  const y=policies.reduce((s,p)=>s+p.w*p.Y[i].reduce((t,z,k)=>t+z*p.D[j][k],0n),0n),q=8n*weight*S[i]*S[j];
  if(y*BigInt(cap[1])>q*BigInt(cap[0]))return null;
  if(y*high[1]>q*high[0])high=[y,q];tests++;
 }const gcd=(a,b)=>b?gcd(b,a%b):a;const d=gcd(...high);return {rays:W.length,terms:terms.length,controls:tests,max:high.map(x=>String(x/d))};
}
function induced(A,m){const s=A.map((_,i)=>i).filter(k=>m>>k&1);return s.map(i=>s.reduce((q,k,j)=>q|((A[i]>>k&1)<<j),0));}
function graphKey(A){const deg=A.map(bits);return A.length+'/'+A.map((m,i)=>deg[i]+':'+deg.filter((_,j)=>m>>j&1).sort((a,b)=>a-b).join(',')).sort().join('/');}
function isomorphic(A,B){if(A.length!==B.length||graphKey(A)!==graphKey(B))return null;const p=A.map(()=>-1),id=p.map((_,i)=>i),da=A.map(bits),db=B.map(bits);function go(remaining,used){if(!remaining)return p.slice();let group,ind=-1;for(const i of id)if(remaining>>i&1){const g=id.filter(j=>!(used>>j&1)&&da[i]===db[j]&&p.every((v,k)=>v<0||((A[i]>>k)&1)===((B[j]>>v)&1)));if(!g.length)return null;if(!group||g.length<group.length){group=g;ind=i;}}
 for(const j of group){p[ind]=j;const z=go(remaining^(1<<ind),used|(1<<j));if(z)return z;p[ind]=-1;}return null;}return go((1<<A.length)-1,0);}
function model(host){if(Number.isInteger(host)&&host>0&&host<=65535)return induced(makeHost('vega'),host);if(host!=='vega'&&host!=='marks')throw Error('unknown host');return makeHost(host);}
function facets(dom,F){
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
}
function replay(packet){
 const A=model(packet.host),g=graphSets(A),reps=combinations(A,packet.exceptions);
 if(!Number.isInteger(packet.exceptions)||packet.exceptions<1||packet.exceptions>=A.length)throw Error('bad host or exceptions');
 if(packet.data.length!==reps.length||packet.data.some((x,i)=>x.m!==reps[i]))throw Error('incomplete physical exception sets');
 const stats={host:packet.host,exceptions:packet.exceptions,orbits:reps.length,physical_exception_sets:0,leaves:0,pulled:0,splits:0,terms:0,controls:0,worst:['0','1']};
 for(let m=1;m<1<<A.length;m++)if(bits(m)===packet.exceptions)stats.physical_exception_sets++;
 for(const x of packet.data){const D=domain(A,g,x.m,...packet.threshold),r=verifyTree(A,D,x.tree,packet.cap);
  for(const k of ['leaves','pulled','splits','terms','controls'])stats[k]+=r[k];
  if(BigInt(r.max[0])*BigInt(stats.worst[1])>BigInt(stats.worst[0])*BigInt(r.max[1]))stats.worst=r.max;
 }
 const [a,d]=packet.threshold.map(BigInt),[b,c]=packet.cap.map(BigInt);
 if(5n*a<2n*d||2n*a>=d||a*(d-2n*a)*c>4n*d*d*b)throw Error('independence fallback exceeds cap');
 return stats;
}

function pairRepresentatives(A){const gs=automorphisms(A),top=(1<<A.length)-1,seen=new Set(),rep=[];for(let m=1;m<top;m++){if(seen.has(m))continue;rep.push(m);for(const g of gs){const x=g.reduce((a,j,i)=>a|((m>>i&1)<<j),0);seen.add(x);seen.add(top^x);}}return rep;}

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
function replayBinary(packet){
 const A=model(packet.host),sets=graphSets(A),reps=pairRepresentatives(A),gs=automorphisms(A);let empty=0,point=0,strictCrossRepairs=0,mixed=0,evaluations=0;
 if(!Array.isArray(packet.palette)||!packet.palette.length||packet.branches?.length)throw Error('invalid two-level proof');
 for(const m of reps){const V=interval(A,sets,m);if(!V.length){empty++;continue;}if(V.length===1)point++;
  let pass=false;for(const policy of packet.palette){
   const r=binarySafety(A,V,policy);if(r){pass=true;mixed+=+(policy.length>1);strictCrossRepairs+=+r.negative;evaluations+=r.checks;break;}
  }if(!pass)throw Error('uncovered partition '+packet.host+' '+m);
 }return {host:packet.host,sites:A.length,automorphisms:gs.length,labelled_unordered_partitions:(1<<(A.length-1))-1,representatives:reps.length,empty,singleton_intervals:point,certified_intervals:reps.length-empty,accepted_controls:evaluations,negative_mixed_coefficients:strictCrossRepairs,mixed_policies_used:mixed,palette:packet.palette.length};
}
function physicalCensus(registered) {
 const A=makeHost('vega'),cases=registered.map(m=>[m,induced(A,m)]),out=[];
 const key=new Map();for(const [m,B] of cases){const z=graphKey(B);if(!key.has(z))key.set(z,[]);key.get(z).push([m,B]);}
 for(let s=1;s<=65535;s++){if(bits(s)<12)continue;const C=induced(A,s),possible=key.get(graphKey(C))||[];
  for(const [m,B]of possible){const p=isomorphic(C,B);if(p){if(new Set(p).size!==C.length||p.some((v,i)=>p.some((w,j)=>((C[i]>>j)&1)!==((B[v]>>w)&1))))throw Error('invalid support isomorphism');out.push([s,m]);break;}}
 }return out;
}
function validateHosts(){
 const A=makeHost('vega'),B=makeHost('marks');
 for(const adj of [A,B]){if(adj.length!==16||adj.some((m,i)=>(m>>i&1)||adj.some((n,j)=>((m>>j)&1)!==((n>>i)&1)||((m>>j)&1)&&Boolean(m&n))))throw Error('not the required simple triangle-free template');}
 const p=[0,1,2,3,4],cyc=i=>(1<<((i+1)%5))|(1<<((i+4)%5));
 const H=[...p.map(i=>cyc(i)|(cyc(i)<<5)),...p.map(i=>cyc(i)|(1<<10)),992],labels=[...H,417,834,676,360,720],full=graphSets(H).maximal;
 if(full.length!==16||labels.some(m=>!full.includes(m))||new Set(labels).size!==16)throw Error('incorrect Grotzsch signatures');
 if(B.some((row,i)=>labels.some((t,j)=>((row>>j)&1)!==+(0===(labels[i]&t)))))throw Error('signature adjacency');
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
 validateHosts();
 const filename=process.argv[2]||'two-level-portfolios.json',p=JSON.parse(readFileSync(new URL(filename,import.meta.url)));
 if(p.kind==='two-level'){
  const census=physicalCensus(p.residual_supports);
  if(census.length!==108||new Set(census.map(v=>v[1])).size!==p.residual_supports.length)throw Error('wrong residual support list');
  const allowed=new Set(p.residual_supports.map(v=>v===65535?'vega':v).concat('marks'));if(p.families.length!==allowed.size||p.families.some(x=>!allowed.delete(x.host)))throw Error('missing host');
  const families=p.families.map(replayBinary),sum=k=>families.reduce((a,b)=>a+b[k],0);
  console.log(JSON.stringify({physical_supports:census.length,orbits:families.length,geometry_cases:sum('representatives'),certified_intervals:sum('certified_intervals'),empty:sum('empty'),checks:sum('accepted_controls'),negative_mixed:sum('negative_mixed_coefficients'),cases_needing_lotteries_in_saved_order:sum('mixed_policies_used'),families},null,2));
 }else if(p.kind==='exceptions'){console.log(JSON.stringify(p.families.map(replay),null,2));}
 else throw Error('unknown physical proof packet');
}

export {physicalCensus, replay};
