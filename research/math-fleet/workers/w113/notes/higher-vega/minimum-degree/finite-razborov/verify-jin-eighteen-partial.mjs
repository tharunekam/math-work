import {readFileSync} from 'node:fs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));

function jinPoly(J){const ids=[...Array(11).keys()],wt=J.wt,C=J.ten_times_inverse,adm=[];for(let m=0;m<2048;m++){if(!J.edges.every(([i,j])=>!((m>>i&1)&&(m>>j&1))))continue;let d=10-ids.reduce((s,i)=>s+(m>>i&1)*wt[i],0);if(d)adm.push([m,d])}
const V=[{kind:'origin',den:1,z:wt.map(()=>0)}];for(let j of ids)V.push({kind:'mark',j,den:10*wt[j],z:ids.map(i=>29*C[i][j]-wt[i]*wt[j])});for(let [m,d] of adm)V.push({kind:'row',m,d,den:10*d,z:ids.map(i=>-29*ids.reduce((s,j)=>s+((m>>j)&1)*C[i][j],0)-wt[i]*d)});
const policies=J.two_unit_endpoint_enumeration[29].attainers.map(([m,p,r])=>({m,p,fam:r,r,base:ids.map(i=>i===p?r/2:((m>>i)&1)*wt[i])}));
return {V,policies};}


function exactHull(J,V,num,den,allowed){const ids=Array.from({length:11},(_,i)=>i),H=[417,834,676,360,720],N=BigInt,abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a),need=(v,s)=>{if(!v)throw Error(s)};
function normalize(den,v,b,p){const vals=[...v,...b.map(z=>z[1])],g=vals.reduce(gcd,den);den/=g;const f=den%2n?2n:1n;return {D:den*f,v:v.map(z=>z/g*f),b:b.map(([m,z])=>[m,z/g*f]).filter(k=>k[1]>0n),p}}
function comb(P,coef,p){let D=P.reduce((s,x,i)=>s+coef[i]*x.D,0n),v=ids.map(k=>P.reduce((s,x,i)=>s+coef[i]*x.v[k],0n)),B={};P.forEach((x,i)=>x.b.forEach(([m,z])=>B[m]=(B[m]||0n)+coef[i]*z));return normalize(D,v,Object.entries(B).map(([m,z])=>[Number(m),z]),p)}
const old=V.map((x,j)=>({x,j})).filter(({x})=>!H.includes(x.m)||allowed.includes(x.m)).map(({x,j})=>{let D=N(2*den*x.den),v=ids.map(i=>D*N(J.wt[i])+N(2*num*x.z[i])),b=x.kind==='row'?[[x.m,N(2*num*29*x.den/x.d)]]:[];return normalize(D,v,b,[j])}),neg=old.filter(s=>s.v.some(z=>z<0n)),F=old.filter(s=>s.v.every(z=>z>=0n));let combos=0;
function det(A){if(!A.length)return 1n;if(A.length===1)return A[0][0];return A[0].reduce((s,x,i)=>s+(i%2?-1n:1n)*x*det(A.slice(1).map(row=>row.filter((_,j)=>j!==i))),0n)}
const axes=neg.map(s=>{const a=ids.filter(i=>s.v[i]<0n);need(a.length===1,'one negative coordinate');return a[0]});
for(let h=1;h<2**neg.length;h++){const sel=neg.filter((_,i)=>h>>i&1),ax=axes.filter((_,i)=>h>>i&1);if(new Set(ax).size<ax.length)continue;for(let b of old){if(sel.includes(b))continue;let P=[...sel,b],M=ax.map(i=>P.map(s=>s.v[i])),c=P.map((_,i)=>(i%2?-1n:1n)*det(M.map(row=>row.filter((_,j)=>j!==i))));if(c.every(q=>q<0n))c=c.map(z=>-z);if(c.some(q=>q<=0n))continue;let s=comb(P,c,P.map(t=>t.p[0]));if(s.v.some(z=>z<0n))continue;F.push(s);combos++}}
function guarded(F,R,prior=0) {
 const w=F.map(s=>N(den)*R.reduce((sum,m)=>sum+s.v.reduce((a,z,i)=>a+((J.R[i]&m)===0?z:0n),0n)+s.b.reduce((a,[r,z])=>a+((r&m)===0?z:0n),0n),0n)-N(R.length*(10*den-num))*s.D);
 const out=[],pos=[],neg=[],index=1<<prior;
 for(let i=0;i<F.length;i++){if(w[i]>=0n)out.push({...F[i],locks:(F[i].locks||0)|(w[i]===0n?index:0)});if(w[i]>0n)pos.push(i);if(w[i]<0n)neg.push(i)}
 let possible=0;const bitcount=n=>{let r=0;while(n){r++;n&=n-1}return r},zero=F.map(s=>s.v.reduce((m,q,i)=>q===0n?m|(1<<i):m,0));
 for(let a of pos)for(let b of neg){
   const u=F[a],v=F[b],common=(u.locks||0)&(v.locks||0),num=bitcount(zero[a]&zero[b])+bitcount(common);
   const p=[...new Set(u.p.concat(v.p))];if(p.length>num+2)continue;
   const q=comb([u,v],[-w[b],w[a]],p);q.locks=common|index;out.push(q);possible++;
 }
 return {out,positive:pos.length,negative:neg.length,cut_edges:possible};
}
return {F,neg:neg.map(s=>s.p),original:old.length,combos,guarded};}


function integerMatrix(J,F,weight1,weight3,Cnum,Cden){
 const masklist=[...new Set(F.flatMap(q=>q.b.map(z=>z[0])).concat(J.R))];
 const need=(test,message)=>{if(!test)throw Error(message)};
 const pol=J.two_unit_endpoint_enumeration[29].attainers,weights=pol.map(z=>z[2]===3?weight3:weight1),nf=weights.reduce((s,z)=>s+z,0);
 const data=F.map((s,ix)=>{let dd=Number(s.D),caps=[...s.v.map(Number),...s.b.map(z=>Number(z[1]))],ms=[...J.R,...s.b.map(z=>z[0])];need(caps.every(z=>Number.isSafeInteger(z)&&z>=0)&&caps.reduce((s,z)=>s+z,0)===29*dd,'caps');function take(scores, m,p){need(scores.every(Number.isSafeInteger),"non-integral priority");let o=caps.map((_,i)=>i).sort((i,j)=>scores[i]-scores[j]||Number(!(m>>i&1))-Number(!(m>>j&1))||Number(i!==p)-Number(j!==p)||i-j),r=29*dd/2,x=caps.map(()=>0);for(let i of o){x[i]=Math.min(r,caps[i]);r-=x[i]}need(!r,'greedy feasible');return x}function adjTo(x){return ms.map(a=>x.reduce((s,z,i)=>s+((a&ms[i])===0?z:0),0))}
 let X=pol.map(([m,p,r])=>{let base=ms.map((_,i)=>i===p?r:i<11?(m>>i&1)*2*J.wt[i]:0),x=take(adjTo(base),m,p);{let y=take(adjTo(base.map((v,i)=>9*dd*v+2*x[i])),m,p);x=x.map((z,i)=>3*z+y[i])}let f=4;need(x.reduce((s,v)=>s+v,0)*2===29*dd*f&&x.every((v,i)=>v>=0&&v<=f*caps[i]),'physical half');return x});return {D:4*dd,X,ms};});
 const B=data.map(s=>Object.fromEntries(masklist.map(mask=>[mask,s.X.map(x=>x.reduce((t,z,i)=>t+((mask&s.ms[i])===0?z:0),0))]))),Npoints=data.length, length=Npoints*(Npoints+1)/2;
 const H=new Array(length),degree=Array(Npoints);let positive=0;
 for(let a=0,pos=0;a<Npoints;a++)for(let b=0;b<=a;b++,pos++){
   let aa=data[a],bb=data[b],sum=0,big=0n;
   for(let k=0;k<pol.length;k++)for(let i=0;i<bb.ms.length;i++){
      const x=bb.X[k][i],y=B[a][bb.ms[i]][k],z=x*y*weights[k];
      if(Number.isSafeInteger(z)&&Number.isSafeInteger(sum+z))sum+=z;
      else{big+=BigInt(sum)+BigInt(x)*BigInt(y)*BigInt(weights[k]);sum=0;}
   }
   H[pos]=(BigInt(sum)+big)*BigInt(Cden)-BigInt(2*841*nf*Cnum)*BigInt(aa.D)*BigInt(bb.D);
   if(a===b){degree[a]=-H[pos];if(degree[a]<=0n)throw Error('Nonnegative diagonal at '+a)}
   else if(H[pos]>0n)positive++;
 }
 return {H,N:Npoints,degree,positive,rows:pol.length,
   boxes:data.reduce((s,q)=>s+q.X.length*q.ms.length,0)};
}

function schurUpper(M,mode=0) {
 const n=M.length,scale=1n<<42n,W=M.map(row=>row.map(x=>x*scale)),on=Array.from({length:n},(_,i)=>i);
 while(on.length){
  let pivot=-1,size=Infinity;
  for(let i of on){
    if(W[i][i]>0n)return false;
    let pos=0,z=0;for(let j of on)if(i!==j&&W[i][j]>0n){pos++;z+=Number(W[i][j])**2/Math.max(1,Number(-W[j][j]))}
    if(!pos){pivot=i;break}
    let metric=mode?z/Math.max(1,Number(-W[i][i])):pos+1e-8*z/Math.max(1,Number(-W[i][i]));
    if(metric<size){size=metric;pivot=i}
  }
  if(pivot<0)return false;
  on.splice(on.indexOf(pivot),1);let P=on.filter(i=>W[i][pivot]>0n);
  if(!P.length)continue;
  const d=-W[pivot][pivot];if(d<=0n)return false;
  for(let a=0;a<P.length;a++)for(let b=0;b<=a;b++){
    let i=P[a],j=P[b],z=W[i][pivot]*W[j][pivot];
    W[i][j]+=(z+d-1n)/d;W[j][i]=W[i][j];
  }
 }
 return true;
}

function verifyCone(matrix,stats) {
  function cover(M,depth){
    stats.cone_nodes++;stats.cone_depth=Math.max(stats.cone_depth,depth);
    if(stats.cone_nodes>400000||depth>70)return false;
    if(M.some((r,i)=>r[i]>0n))return false;
    if(schurUpper(M,0)||schurUpper(M,1)){stats.schur++;return true}
    let ia=-1,ib=-1,best=-1;
    for(let i=0;i<M.length;i++)for(let j=0;j<i;j++)if(M[i][j]>0n){
      const fit=Number(M[i][j])/Math.sqrt(Math.max(1,Number(-M[i][i]))*Math.max(1,Number(-M[j][j])));
      if(fit>best){best=fit;ia=i;ib=j}
    }
    if(ia<0)return true;
    const ratio=Math.sqrt(Math.max(1,Number(-M[ib][ib]))/Math.max(1,Number(-M[ia][ia])));
    let a=BigInt(Math.max(1,Math.round(20*ratio/Math.min(1,ratio)))),b=BigInt(Math.max(1,Math.round(20/Math.min(1,ratio))));
    const gcd=(a,b)=>b?gcd(b,a%b):a,g=gcd(a,b);a/=g;b/=g;
    const n=M.length,active=Array.from({length:n},(_,i)=>i).filter(i=>M[i].some(x=>x>0n)),
      inner=a*a*M[ia][ia]+2n*a*b*M[ia][ib]+b*b*M[ib][ib];
    if(inner>0n)return false;
    for(let cut of [ia,ib]){
      const v=active.filter(i=>i!==cut);v.push(-1);
      const T=v.map(i=>v.map(j=>i===-1?(j===-1?inner:a*M[ia][j]+b*M[ib][j]):j===-1?a*M[i][ia]+b*M[i][ib]:M[i][j]));
      if(!cover(T,depth+1))return false;
    }
    return true;
  }
  return cover(matrix,0);
}

function exceptionalSupports({N,H,degree,positive},opt={}) {
  const id=(i,j)=>i>=j?i*(i+1)/2+j:j*(j+1)/2+i;
  const compatible=new Uint8Array(H.length),adj=Array.from({length:N},()=>[]),positivePairs=[];
  for(let i=0,p=0;i<N;i++)for(let j=0;j<=i;j++,p++){
    const v=H[p];compatible[p]=Number(i===j||v>=0n||v*v<degree[i]*degree[j]);
    if(i!==j&&v>0n){adj[i].push([j,v]);adj[j].push([i,v]);positivePairs.push([i,j])}
  }
  const active=Array.from({length:N},(_,i)=>i).filter(i=>adj[i].length);
  const cache=new Map(),ok=(a,b)=>compatible[id(a,b)];const st={cone_nodes:0,cone_depth:0,schur:0};let visits=0,maxDepth=0,dominant=0,splits=0,maxWidth=0;
  function verify(L,depth){
    visits++;maxDepth=Math.max(depth,maxDepth);maxWidth=Math.max(maxWidth,L.length);
    let key=L.join(',');if(cache.has(key))return cache.get(key);
    const present=new Uint8Array(N);L.forEach(i=>present[i]=1);
    const P=L.map(i=>adj[i].filter(([j])=>present[j])),ix=new Map(L.map((v,i)=>[v,i])),
      W=P.map((row,i)=>row.map(([j,v])=>[ix.get(j),v,Number(v)/Number(degree[L[i]])]));
    const vector=new Float64Array(L.length);vector.fill(1);
    let proposal=new Float64Array(L.length),ratio=0;
    for(let k=0;k<45;k++){
      ratio=0;let scale=0;
      for(let i=0;i<L.length;i++){
        let z=0;for(let [j,_,factor]of W[i])z+=factor*vector[j];
        ratio=Math.max(ratio,z/vector[i]);proposal[i]=.5*(z+vector[i]);scale=Math.max(scale,proposal[i]);
      }
      if(ratio<.999999){
        const floor=Math.min(...vector),R=Array.from(vector,x=>BigInt(Math.max(1,Math.round(1000*x/floor))));
        if(W.every((row,i)=>row.reduce((s,[j,z])=>s+z*R[j],0n)<=degree[L[i]]*R[i])){
          dominant++;cache.set(key,true);return true;
        }
      }
      for(let i=0;i<L.length;i++)vector[i]=1e-12+proposal[i]/scale;
    }
    let pivot=-1,improvement=-1;
    for(let x=0;x<L.length;x++){
      let score=0;for(let j=0;j<L.length;j++)if(!ok(L[x],L[j]))score+=vector[j];
      score*=vector[x];if(score>0&&score>improvement){improvement=score;pivot=L[x]}
    }
    if(pivot<0){let result=verifyCone(L.map(i=>L.map(j=>H[id(i,j)])),st);cache.set(key,result);return result}
    splits++;
    let passed=verify(L.filter(i=>i!==pivot),depth+1)&&verify(L.filter(i=>ok(i,pivot)),depth+1);
    cache.set(key,passed);return passed;
  }
  for(let [a,b]of positivePairs){
    const region=active.filter(i=>ok(i,a)&&ok(i,b));if(!verify(region,0))return {passed:false,a,b,region};
  }
  return {passed:true,...st,positive_pairs:positive,active_vertices:active.length,root_certificates:positivePairs.length,subchecks:visits,
    unique_supports:cache.size,scaled_diagonal_checks:dominant,restricted_support_splits:splits,max_depth:maxDepth,max_support:maxWidth};
}

function checkCoveredFamilies(J,families) {
 const H=[417,834,676,360,720],V=jinPoly(J).V;
 for(let mask=0;mask<32;mask++)if(H.filter((_,i)=>mask>>i&1).length===4){
  const R=families.find(q=>q.mask===mask);if(!R||R.minimum_degree_upper.join('/')!=='18/53')throw Error('Unbound four-signature cut');
  const rowScore=r=>J.wt.reduce((s,_,i)=>s+(r>>i&1)*R.mark_weights[i],0)+R.witness_weights*R.exhibited_bad_signatures.filter(m=>(m&r)===0).length;
  for(let r=0;r<2048;r++)if(J.edges.every(([i,j])=>!((r>>i&1)&&(r>>j&1)))&&rowScore(r)>R.max_incidence)throw Error('dual row');
  if(!R.exhibited_bad_signatures.some(r=>rowScore(r)<R.max_incidence))throw Error('missing strictness');
 }
 const selection=[
  {name:'at_most_one',allow:[417],guards:[],weights:[1,9],cap:[19999,1000000]},
  {name:'opposite_pair_with_optional_middle',allow:[417,834,676],guards:[417,676],weights:[0,1],cap:[1999,100000]},
  {name:'three_spread',allow:[417,834,360],guards:[417,834,360],weights:[0,1],cap:[1999,100000]}];
 return selection.map(({name,allow,guards,weights,cap})=>{
  const base=exactHull(J,V,8,53,allow),points=guards.length?base.guarded(base.F,guards).out:base.F;
  const K=integerMatrix(J,points,...weights,...cap),proof=exceptionalSupports(K);
  if(!proof.passed)throw Error('Failed support cover for '+name);
  return {name,allow,guards,cap,weights,points:points.length,unordered_pairs:points.length*(points.length+1)/2,box_coordinates:K.boxes,proof};
 });
}

const result=checkCoveredFamilies(read('./verified-jin.json').data,read('./marked-families.json'));
if(JSON.stringify(result)!==JSON.stringify(read('./verified-jin-eighteen-partial.json')))throw Error('Output differs from retained source receipt');
console.log(JSON.stringify(result,null,2));
