'use strict';
// Counts projective diagonal assignments over F_3 with nullity at least the specified cutoff.
// A row with projective value infinity is omitted, and finite values set the diagonal.
function projectiveSolutions(A, cut) {
 const norm=x=>(x%3+3)%3;
 const sub=(M,i)=>M.filter((_,j)=>i!==j).map(r=>r.filter((_,j)=>i!==j));
 function cutBound(M,wanted){
  const n=M.length;
  if(wanted<=0)return true;
  if(2*wanted>n)return false;
  const lastBit=1<<(n-1);
  for(let mask=1;mask<lastBit;mask++){
   let I=[],J=[];for(let i=0;i<n;i++)((mask>>i)&1?I:J).push(i);
   if(I.length<wanted||J.length<wanted)continue;
   const m=I.map(i=>J.map(j=>M[i][j]));let rank=0;
   for(let j=0;j<J.length;j++){
    let k=rank;while(k<m.length&&!m[k][j])k++;
    if(k===m.length)continue;
    [m[k],m[rank]]=[m[rank],m[k]];const x=m[rank][j];
    for(let i=rank+1;i<m.length;i++){
      const c=x*m[i][j]%3;if(c)for(let s=j+1;s<J.length;s++)m[i][s]=norm(m[i][s]-c*m[rank][s]);
    }
    if(++rank===wanted)return true;
   }
  }
  return false;
 }
function find(M,t){
 const n=M.length;if(t>n)return [];
 if(2*(n-t+1)<=n&&cutBound(M,n-t+1))return [];
 if(n===0)return [[]];
 const v=0, I=Array.from({length:n-1},(_,j)=>j+1),u=M[0].findIndex(z=>z!==0),S=find(sub(M,0),t).map(a=>[3,...a]);
 if(u<0){for(const d of [1,2])S.push(...find(sub(M,0),t).map(a=>[d,...a]));S.push(...find(sub(M,0),t-1).map(a=>[0,...a]));return S;}
 const child=f=>I.map(i=>I.map(j=>i===j?0:norm(f(i,j))));
 for(const d of [1,2]){
  const v=find(child((i,j)=>M[i][j]-d*M[0][i]*M[0][j]),t);
  for(const a of v)S.push([d,...a.map((b,k)=>b===3?3:norm(b+d*M[0][k+1]**2))]);
 }
 const k=M[0][u], B=child((i,j)=>i===u?k*M[0][j]:j===u?k*M[0][i]:M[i][j]-k*(M[0][i]*M[u][j]+M[u][i]*M[0][j]));
 for(const a of find(B,t)){
  S.push([0,...a.map((b,j0)=>{const j=j0+1;if(j===u)return [3,2,1,0][b];return b===3?3:norm(b+2*k*M[0][j]*M[u][j]);})]);
 }
 return S;
}return find(A,cut);}

function rk(A,p){let a=A.map(r=>r.map(c=>(c%p+p)%p)),m=a.length,n=a[0]?.length||0,r=0,ps=[];for(let j=0;j<n;j++){let i=r;while(i<m&&!a[i][j])i++;if(i===m)continue;[a[r],a[i]]=[a[i],a[r]];let inv=1;while(a[r][j]*inv%p!==1)inv++;a[r]=a[r].map(x=>x*inv%p);for(let l=0;l<m;l++)if(l!==r&&a[l][j]){let q=a[l][j];a[l]=a[l].map((x,t)=>(x-q*a[r][t]+p*p)%p);}ps.push(j);r++;}const K=[];for(let j=0;j<n;j++)if(!ps.includes(j)){let v=Array(n).fill(0);v[j]=1;ps.forEach((c,i)=>v[c]=(p-a[i][j])%p);K.push(v);}return {r,ps,K};}
function projectiveChart(d,rows,rk) {
 const n=d.length,V=Array.from({length:n},(_,i)=>i);
 const F=V.filter(i=>d[i]<3),T=V.filter(i=>d[i]===3);
 const A=F.map(i=>F.map(j=>i===j?d[i]:rows[i]>>j&1));
 const R=rk(A,3),K=R.K, all=V.map(i=>K.map(w=>d[i]!==3?w[F.indexOf(i)]:w.reduce((s,x,j)=>s+x*(rows[i]>>F[j]&1),0)%3));
 const phi=K.flatMap((v,i)=>K.slice(i).map((_,j)=>all.map((w,a)=>w[i]*w[i+j]*(d[a]===3?2:1)%3)));
 const P=R.ps,J=F.map((_,i)=>i).filter(i=>!P.includes(i)),s=P.length;
 const inv=P.map((i,k)=>P.map(j=>A[i][j]).concat(P.map((_,j)=>Number(k===j))));
 const mod9=x=>(x%9+9)%9;
 for(let j=0;j<s;j++){
  let i=j;while(i<s&&inv[i][j]%3===0)i++;if(i===s)throw Error('failed unit pivot');
  [inv[i],inv[j]]=[inv[j],inv[i]];const f=[0,1,5,0,7,2,0,4,8][inv[j][j]];
  inv[j]=inv[j].map(x=>x*f%9);
  for(let q=0;q<s;q++)if(q!==j){const f=inv[q][j];inv[q]=inv[q].map((x,l)=>mod9(x-f*inv[j][l]));}
 }
 const e=J.flatMap((i,ix)=>J.slice(ix).map(j=>{
   let z=A[i][j];for(let a=0;a<s;a++)for(let b=0;b<s;b++)z-=A[i][P[a]]*inv[a][s+b]*A[P[b]][j];
   z=mod9(z);if(z%3!==0)throw Error('inconsistent mod 3');return z/3;
 }));
 const dr=rk(phi,3).r,aug=rk(phi.map((v,i)=>v.concat(e[i])),3).r;
 return {infinities:T.length,rank:R.r,derivative:dr,augmented:aug,phi,e,K,F,T,P,J};
}
function exactKernel(A) {
 const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
 const reduce=v=>{const g=v.reduce(gcd,0n);return g>1n?v.map(x=>x/g):v;};
 const a=A.map(row=>row.map(BigInt)),n=a[0].length,m=a.length,P=[];let r=0;
 for(let j=0;j<n&&r<m;j++){let q=r;while(q<m&&!a[q][j])q++;if(q===m)continue;
  [a[q],a[r]]=[a[r],a[q]];
  for(let i=0;i<m;i++)if(i!==r&&a[i][j]){const b=a[i][j],c=a[r][j];a[i]=reduce(a[i].map((x,k)=>c*x-b*a[r][k]));}
  P.push(j);r++;
 }
 const free=Array.from({length:n},(_,j)=>j).filter(j=>!P.includes(j));
 const basis=free.map(j=>{const v=Array(n).fill(0n),d=P.reduce((z,p,i)=>z*a[i][p]/gcd(z,a[i][p]),1n);
   v[j]=d;P.forEach((p,i)=>v[p]=-d*a[i][j]/a[i][p]);return reduce(v);});
 for(const k of basis)for(const row of A)if(row.reduce((s,x,j)=>s+BigInt(x)*k[j],0n)!==0n)throw Error('invalid exact kernel');
 return {rank:r,free,basis:basis.map(k=>k.map(Number))};
}
function audit(){
 const indices=n=>Array.from({length:n},(_,i)=>i);
 function direct(M,d){const I=indices(d.length).filter(i=>d[i]<3);return I.length-rk(I.map(i=>I.map(j=>i===j?d[i]:M[i][j])),3).r;}
 let smallGraphs=0,smallAssignments=0,smallTails=0;
 for(let n=1;n<=4;n++){const I=indices(n),pairs=I.flatMap(i=>I.slice(i+1).map(j=>[i,j]));for(let code=0;code<3**pairs.length;code++){
  const M=I.map(()=>I.map(()=>0));let z=code;
  for(const [i,j] of pairs){M[i][j]=M[j][i]=z%3;z=Math.floor(z/3);}
  const dist=I.map(()=>[]).concat([[]]);for(let c=0;c<4**n;c++){
    const d=I.map((_,i)=>(c>>(2*i))&3);dist[direct(M,d)].push(d.join(''));smallAssignments++;
  }
  for(let cut=1;cut<=n;cut++){const ref=dist.slice(cut).flat().sort(),got=projectiveSolutions(M,cut).map(s=>s.join('')).sort();
    if(JSON.stringify(ref)!==JSON.stringify(got))throw Error('small projective direct comparison');smallTails++;}
  smallGraphs++;
 }}
 const V=indices(17),sq=new Set(indices(8).map(t=>(t+1)**2%17));
 const M=V.map(i=>V.map(j=>Number(sq.has((i-j+17)%17)))),rows=M.map(row=>row.reduce((s,x,j)=>s+(x<<j),0));
 const sols=projectiveSolutions(M,5), keys=sols.map(d=>d.join('')).sort();
 if(new Set(keys).size!==sols.length||sols.length!==1224)throw Error('coverage');
 const permutation=[9,3,14,7,0,2,16,5,10,12,15,8,11,1,6,4,13], W=permutation.map(i=>permutation.map(j=>M[i][j]));
 const again=projectiveSolutions(W,5).map(d=>V.map(i=>d[permutation.indexOf(i)]).join('')).sort();
 if(JSON.stringify(again)!==JSON.stringify(keys))throw Error('second order differs');
 const counts={},reps={}, automorphisms=[1,2,4,8,9,13,15,16].flatMap(a=>V.map(b=>V.map(i=>(a*i+b)%17)));
 for(const d of sols){
  if(direct(M,d)!==5)throw Error('false candidate');
  const x=projectiveChart(d,rows,rk),key=[x.infinities,x.derivative,x.augmented].join('/');
  if(x.derivative!==14||x.augmented!==15)throw Error('unobstructed point');
  counts[key]=(counts[key]||0)+1;
  const orbit=automorphisms.map(p=>p.map(i=>d[i]).join('')).sort();
  const least=orbit[0];
  if(!reps[least]){const c=projectiveChart(least.split('').map(Number),rows,rk);
   const left=rk(V.map(i=>c.phi.map(z=>z[i])),3).K[0];
   if(!left||left.reduce((z,x,j)=>z+x*c.e[j],0)%3===0)throw Error('failed dual witness');
   reps[least]={projectiveDigits:least,orbitSize:new Set(orbit).size,infinities:c.T,finiteUnitPivot:c.P.map(i=>c.F[i]),rankOfFiniteBlock:c.rank,schurDigit:c.e,leftAnnihilator:left};}
 }
 if(Object.values(reps).reduce((z,r)=>z+r.orbitSize,0)!==sols.length)throw Error('orbit discrepancy');
 const d=[-2,-4,-2,0,-4,0,0,0,-2,-2,0,0,0,-4,0,-2,-4];
 const rational=exactKernel(M.map((row,i)=>row.map((v,j)=>i===j?d[i]:v)));
 if(rational.rank!==13||rational.basis.length!==4)throw Error('integral rank');
 return {graph:'Paley(17)',prime:3,residueChoices:'0,1,2 finite diagonal; 3 denotes infinity',projectiveAssignments:4**17,smallGraphs,smallAssignments,smallTails,
  retainedByBothOrders:sols.length,maximumNullity:5,countsByInfinitiesDerivativeAugmented:counts,
  affineOrbits:Object.values(reps).sort((x,y)=>x.projectiveDigits.localeCompare(y.projectiveDigits)),
  integerDiagonal:d,rationalRank:rational.rank,nullVectorFreeColumns:rational.free,integerNullBasis:rational.basis,
  minimumFitRankOverQ:13,minimumFitRankOverQ3:13};
}
console.log(JSON.stringify(audit(),null,2));
