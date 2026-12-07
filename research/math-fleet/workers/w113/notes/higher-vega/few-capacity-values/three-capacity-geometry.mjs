import {copositiveOnTriples} from './copositivity-three.mjs';
function makeHost(name){
  const marked=typeof name==='string' && /^marked[1-9][0-9]*$/.test(name);
  if(marked || typeof name==='number'){
    const mask=marked?Number(name.slice(6)):name;
    if(!Number.isSafeInteger(mask)||mask<1||mask>65535)throw Error('invalid support mask');
    const a=makeHost(marked?'marks':'vega'),sites=a.map((_,i)=>i).filter(i=>(mask>>i)&1);
    return sites.map(i=>sites.reduce((row,j,k)=>row|(((a[i]>>j)&1)<<k),0));
  }
  if(name!=='marks'&&name!=='vega')throw Error('unknown capacity template');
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
function graphSets(A){
 const b=Array(1<<A.length).fill(false),all=[],maximal=[];b[0]=true;
 for(let m=1;m<b.length;m++){const j=31-Math.clz32(m&-m);if(b[m&(m-1)]&&!(A[j]&m)){b[m]=true;all.push(m);if(A.every((r,j)=>(m>>j&1)||(m&r)))maximal.push(m);}}
 return {b,all,maximal};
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

function markedPartitions(A) {
 const n=A.length,full=(1<<n)-1,seen=new Uint8Array(n*(full+1)),list=[],perms=automorphisms(A);
 const marks=new Map();
 for(const p of perms){const T=new Uint16Array(full+1);for(let i=1;i<=full;i++)T[i]=T[i&(i-1)]|(1<<p[31-Math.clz32(i&-i)]);marks.set(p,T);}
 for(let v=0;v<n;v++){const rem=full^(1<<v);for(let m=1;m<rem;m++){if((m&~rem)||m>=(rem^m)||seen[v*(full+1)+m])continue;
  list.push([v,m]);for(const p of perms){const t=marks.get(p)[m],r=full^(1<<p[v]);seen[p[v]*(full+1)+Math.min(t,r^t)]=1;}}}
 return list;
}
function groupedGeometry(A,g,groups,cutA=2,cutD=5){
 const keys=A.map((_,i)=>groups.findIndex(x=>x>>i&1)),width=groups.map(bits);
 const R=[[1,0,0],[0,1,0],[0,0,1]],seen=new Set(R.map(r=>r.join()));
 for(const I of g.maximal){const r=groups.map((x,i)=>cutA*width[i]-cutD*bits(I&x));if(!seen.has(r.join())){R.push(r);seen.add(r.join());}}
 const out=[],coords=[],ids=new Set(),gcd=(x,y)=>y?gcd(y,x%y):Math.abs(x);
 for(let i=0;i<R.length;i++)for(let j=0;j<i;j++){
   const a=R[i],b=R[j],z=[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
   if(z.every(t=>t<=0))for(let k=0;k<3;k++)z[k]=-z[k];
   if(z.some(t=>t<0)||z.every(t=>!t))continue;const d=z.reduce(gcd,0);for(let k=0;k<3;k++)z[k]/=d;
   if(ids.has(z.join()))continue;ids.add(z.join());
   if(R.every(row=>row[0]*z[0]+row[1]*z[1]+row[2]*z[2]>=0)){coords.push(z);out.push(keys.map(k=>z[k]));}
 }return {W:out,coords,rows:R,groups};
}

function threeGeometry(A,g,v,m){return groupedGeometry(A,g,[1<<v,m,((1<<A.length)-1)^(1<<v)^m]);}
function stationaryComparison(q) {
 const n=q.length,I=q.map((_,i)=>i);
 if(I.some(i=>q[i][i]<0n))return false;
 const neg=(i,j)=>q[i][j]<0n;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(neg(i,j)&&q[i][j]*q[i][j]>q[i][i]*q[j][j])return false;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
   if(!neg(i,j)&&!neg(i,k)&&!neg(j,k))continue;
   const f=q[k][k],d=q[i][k]-f,e=q[j][k]-f;
   const a=q[i][i]-2n*q[i][k]+f,b=q[i][j]-q[i][k]-q[j][k]+f,c=q[j][j]-2n*q[j][k]+f,det=a*c-b*b;
   if(a<=0n||det<=0n)continue;const x=b*e-c*d,y=b*d-a*e;
   if(x>0n&&y>0n&&x+y<det&&f*det+d*x+e*y<0n)return false;
 }return true;
}
function threeCopositive(q){const pass=copositiveOnTriples(q);if(pass!==stationaryComparison(q))throw Error('quadratic criteria disagree');return pass;}
function threeSafety(A,W,terms) {
 if(!W.length)return true;const R=W.length,S=W.map(v=>v.reduce((a,b)=>a+b,0)),q=S.map(()=>Array(R).fill(0));let total=0,fast=true;
 for(const [I,J,s,w] of terms){
  if(!Number.isSafeInteger(w)||w<=0||!Number.isInteger(s)||s<0||s>5||!Number.isInteger(I)||I<=0||!Number.isInteger(J)||J<=0||(I&J)||I>=(1<<A.length)||J>=(1<<A.length)||A.some((r,i)=>((I>>i&1)&&(r&I))||((J>>i&1)&&(r&J))))throw Error('bad half rule');
  const y=W.map(v=>select(v,A,I,J,s)),deg=y.map(v=>A.map(mask=>v.reduce((a,z,i)=>a+z*(mask>>i&1),0)));total+=w;
  for(let i=0;i<R;i++)for(let j=0;j<=i;j++)q[i][j]-=25*w*y[i].reduce((a,z,k)=>a+z*deg[j][k],0);
 }if(!total)throw Error('empty portfolio');
 if(!Number.isSafeInteger(32*total*Math.max(...S)**2))throw Error('integer range exceeded');
 for(let i=0;i<R;i++)for(let j=0;j<=i;j++){q[i][j]+=4*total*S[i]*S[j];if(q[i][j]<0){if(i===j)return false;fast=false;}q[j][i]=q[i][j];}
 return fast||threeCopositive(q.map(r=>r.map(BigInt)));
}
function standardRules(A,g){const id=A.map((_,i)=>i),P=[];for(const I of g.maximal)for(const J of g.all)if(!(I&J)&&id.every(i=>(I>>i&1)||(J>>i&1)||(A[i]&J)))P.push([I,J,0,1]);return P;}
function middle(W,i,j){const a=W[i],b=W[j],S=a.reduce((s,x)=>s+x,0n),T=b.reduce((s,x)=>s+x,0n),m=a.map((z,k)=>z*T+b[k]*S),gcd=(a,b)=>b?gcd(b,a%b):a,d=m.reduce(gcd,0n);return m.map(x=>x/d);}
function threeFacets(D){
 const all=D.coords.map((_,i)=>i),F=[],seen=new Set();
 for(const r of D.rows){const f=all.filter(k=>r.reduce((a,x,i)=>a+x*D.coords[k][i],0)===0);
 if(!f.length||f.length===all.length||seen.has(f.join()))continue;seen.add(f.join());F.push(f);}
 return F.filter(f=>!F.some(h=>h.length>f.length&&f.every(k=>h.includes(k))));
}

function decodeCorner(A,v,code){
 const n=A.length,S=v.reduce((s,a)=>s+BigInt(a),0n),mask=Math.floor(code/(n+1)),pivot=code%(n+1);
 if(!Number.isSafeInteger(code)||code<0||mask>=1<<n||(pivot<n&&((mask>>pivot)&1)))throw Error('invalid physical corner code');
 const y=v.map((a,k)=>2n*BigInt(a)*BigInt(mask>>k&1));
 if(pivot<n)y[pivot]=S-y.reduce((s,x)=>s+x,0n);
 if(y.some((x,k)=>x<0n||x>2n*BigInt(v[k]))||y.reduce((a,b)=>a+b,0n)!==S)throw Error('half outside the physical capacity box');
 return {y,S,Ay:A.map(mask=>y.reduce((s,t,k)=>s+(mask>>k&1?t:0n),0n))};
}
function confirmRecipe(A,W,t,D,stats){
 if(t.p){if(!threeSafety(A,W,t.p))throw Error('nonpositive portfolio');stats.portfolio_leaves++;stats.portfolio_terms+=t.p.length;return;}
 if(t.codes){
  if(t.codes.length!==W.length||W.length>3)throw Error('physical corner count');
  const ends=W.map((v,k)=>decodeCorner(A,v,t.codes[k]));
  const Q=ends.map(a=>ends.map(b=>4n*a.S*b.S-25n*a.y.reduce((s,z,k)=>s+z*b.Ay[k],0n)));
  if(!threeCopositive(Q))throw Error('physical corner gap');
  stats.physical_leaves++;return;
 }
 if(t.split){const [i,j]=t.split;
  if(t.split.length!==2||![i,j].every(k=>Number.isInteger(k)&&k>=0&&k<W.length)||i===j||W.length>3)throw Error('unavailable edge');
  const mid=middle(W.map(v=>v.map(BigInt)),i,j).map(z=>{const t=Number(z);if(!Number.isSafeInteger(t))throw Error('midpoint beyond integer range');return t;});
  const L=W.slice(),R=W.slice();L[i]=mid;R[j]=mid;stats.bisections++;
  confirmRecipe(A,L,t.left,null,stats);confirmRecipe(A,R,t.right,null,stats);return;
 }
 if(!D||!Number.isInteger(t.apex)||t.apex<0||t.apex>=W.length)throw Error('invalid apex');
 const fs=threeFacets(D).filter(f=>!f.includes(t.apex));
 if(!fs.length||fs.length!==t.children?.length)throw Error('incomplete polygon');
 stats.polygons_pulled++;
 for(const [i,f] of fs.entries()){const vertices=[t.apex,...f].sort((a,b)=>a-b);
  if(vertices.length>3)throw Error('nontriangular face');
  confirmRecipe(A,vertices.map(k=>W[k]),t.children[i],null,stats);
 }
}
function replayMarked(host,packet){
 const A=makeHost(host),g=graphSets(A),reps=markedPartitions(A),rules=standardRules(A,g),cache=[];
 const repairs=new Map(packet.map(([v,m,r])=>[v+','+m,r]));
 if(repairs.size!==packet.length)throw Error('duplicate distinguished partition');
 const stats={labelled_choices:A.length*(2**(A.length-2)-1),symmetry_representatives:reps.length,empty:0,standard_single_policy:0,extra_regions:0,polygons_pulled:0,bisections:0,portfolio_leaves:0,portfolio_terms:0,physical_leaves:0};
 for(const [v,m] of reps){const d=threeGeometry(A,g,v,m),W=d.W,key=v+','+m;
  if(!W.length){stats.empty++;continue;}
  if(repairs.has(key)){confirmRecipe(A,W,repairs.get(key),d,stats);repairs.delete(key);stats.extra_regions++;continue;}
  const ok=cache.find(p=>threeSafety(A,W,[p]))||rules.find(p=>!cache.includes(p)&&threeSafety(A,W,[p]));
  if(!ok)throw Error('unproved distinguished partition '+host+' '+key);
  if(!cache.includes(ok))cache.push(ok);stats.standard_single_policy++;
 }
 if(repairs.size)throw Error('unconsumed proof');return stats;
}
export {makeHost, automorphisms, graphSets, groupedGeometry, standardRules, threeSafety, confirmRecipe, replayMarked};
