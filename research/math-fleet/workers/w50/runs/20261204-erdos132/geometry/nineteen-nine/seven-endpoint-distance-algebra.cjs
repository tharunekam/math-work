'use strict';
function fullGramRows(W,order){
 const dim=order.length,E=[],edge=Array.from({length:7},()=>[]),mon=new Map();
 for(let i=0;i<dim;i++)for(let j=i;j<dim;j++)for(let k=j;k<dim;k++)mon.set([i,j,k].join(','),mon.size);
 const rank=(a,b)=>a===b?0:order.indexOf(W[edge[a][b]])+1;
 for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){edge[i][j]=edge[j][i]=E.length;E.push([i,j]);}
 const gram=(a,b)=>Array.from({length:dim},(_,u)=>(rank(0,a)>u)+(rank(0,b)>u)-(rank(a,b)>u));
 const G=Array.from({length:7},(_,a)=>Array.from({length:7},(_,b)=>gram(a,b)));
 const triples=[];for(let a=1;a<7;a++)for(let b=a+1;b<7;b++)for(let c=b+1;c<7;c++)triples.push([a,b,c]);
 const perms=[[0,1,2,1],[1,2,0,1],[2,0,1,1],[0,2,1,-1],[2,1,0,-1],[1,0,2,-1]];
 const index=Array.from({length:dim},(_,i)=>Array.from({length:dim},(_,j)=>Array.from({length:dim},(_,k)=>mon.get([i,j,k].sort((a,b)=>a-b).join(',')))));
 const rows=[];for(let h=0;h<triples.length;h++)for(let g=0;g<=h;g++){
  const A=triples[h],B=triples[g],v=Array(mon.size).fill(0);
  for(const [l,m,n,s] of perms){const x=G[A[0]][B[l]],y=G[A[1]][B[m]],z=G[A[2]][B[n]];
   for(let i=0;i<dim;i++)if(x[i])for(let j=0;j<dim;j++)if(y[j])for(let k=0;k<dim;k++)v[index[i][j][k]]+=s*x[i]*y[j]*z[k];
  }if(v.some(x=>x!==0))rows.push(v);
 }return {rows,mon:[...mon.keys()]};
}
function rowCone(rows,maxProducts=30000){
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;};
 const norm=r=>{let g=0n;for(const x of r){g=gcd(x,g);if(g===1n)break;}if(g>1n)for(let j=0;j<r.length;j++)r[j]/=g;return r;};
 const bad=r=>!r.some(x=>x>0n)||!r.some(x=>x<0n);
 const basis=[],d=rows[0].length;
 function elim(r,s,k){const v=r[k],h=s[k],g=gcd(v,h),u=h/g,w=v/g;return norm(r.map((a,j)=>a*u-s[j]*w));}
 for(let v of rows){let r=v.map(BigInt);for(let i=0;i<d;i++)if(r[i]&&basis[i])r=elim(r,basis[i],i);let k=r.findIndex(x=>x!==0n);if(k<0)continue;
  if(bad(r))return {ok:false,rule:'identities'};if(r[k]<0n)r=r.map(x=>-x);
  for(let j=0;j<d;j++)if(basis[j]?.[k]){basis[j]=elim(basis[j],r,k);if(bad(basis[j]))return {ok:false,rule:'span'};}basis[k]=r;
 }
 const free=Array.from({length:d},(_,j)=>j).filter(j=>!basis[j]);
 let facets=[...basis.filter(x=>x).map(r=>free.map(j=>-r[j])),...free.map((_,i)=>free.map((_,j)=>i===j?1n:0n))];let dims=free.length;
 while(dims--&&facets.length){
  const n=facets[0].length;let col=0,score=Infinity;
  for(let k=0;k<n;k++){const P=facets.filter(r=>r[k]>0n).length,N=facets.filter(r=>r[k]<0n).length;if(P*N<score){col=k;score=P*N;}}
  if(score>maxProducts)return {ok:true,free:free.length,relaxed:true};
  const top=facets.filter(r=>r[col]>0n),low=facets.filter(r=>r[col]<0n),out=new Map();
  function put(v){const r=norm(v.filter((_,k)=>k!==col));if(!r.some(x=>x>0n))return false;if(r.some(x=>x<0n))out.set(r.join(','),r);return true;}
  for(const r of facets)if(!r[col]&&!put(r))return {ok:false,rule:'cone'};
  for(const a of top)for(const b of low){const g=gcd(a[col],b[col]);if(!put(a.map((v,j)=>v*(-b[col]/g)+b[j]*(a[col]/g))))return {ok:false,rule:'cone'};}
  // Variables not yet eliminated must stay positive.
  facets=[...out.values(),...Array.from({length:n-1},(_,i)=>Array.from({length:n-1},(_,j)=>i===j?1n:0n))];
 }
 return {ok:true,free:free.length};
}
function algebraMatrices(W,order,extra=[],rawRows=null,returnBasis=false){
 const dim=order.length;
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;};
 function normalize(r){let g=0n;for(const x of r){if(x)g=gcd(x,g);if(g===1n)break;}if(g>1n)r=r.map(x=>x/g);let h=r.find(v=>v);return h<0n?r.map(x=>-x):r;}
 function eliminate(r,s,k){const a=r[k],b=s[k],g=gcd(a,b),u=b/g,v=a/g;return normalize(r.map((x,j)=>x*u-s[j]*v));}
 function gauss(rows,N){const basis=Array(N).fill(null);for(const r0 of rows){let r=r0;for(let i=0;i<N;i++)if(r[i]&&basis[i])r=eliminate(r,basis[i],i);let k=r.findIndex(x=>x!==0n);if(k<0)continue;r=normalize(r);for(let j=0;j<N;j++)if(basis[j]&&basis[j][k])basis[j]=eliminate(basis[j],r,k);basis[k]=r;}return basis;}
 function mons(D){const a=[];function rec(w,last){if(w.length===D){a.push(w);return;}for(let i=last;i<dim;i++)rec([...w,i],i);}rec([],0);return a;}
 const U=mons(3),V=mons(4),pos=new Map(V.map((x,j)=>[x.join(','),j])),mm=Array.from({length:dim},(_,i)=>U.map(v=>pos.get([...v,i].sort((a,b)=>a-b).join(','))));
 const B=gauss([...(rawRows??fullGramRows(W,order).rows).map(a=>a.map(BigInt)),...extra],U.length),C=[];
 for(const b of B)if(b)for(let k=0;k<dim;k++){const r=Array(V.length).fill(0n);for(let j=0;j<U.length;j++)r[mm[k][j]]=b[j];C.push(r);}
 const H=gauss(C,V.length),Ufree=U.map((_,i)=>i).filter(i=>!B[i]),Vfree=V.map((_,i)=>i).filter(i=>!H[i]);
 let D=1n;for(const v of H)if(v){const a=v.find(x=>x);D=D/gcd(D,a)*a;}
 const coeff=mm.map(table=>Ufree.map(i=>{let k=table[i],r=H[k];if(!r)return Vfree.map(j=>j===k?D:0n);
   return Vfree.map(j=>-r[j]*(D/r[k]));}));
 return {coeff,source:Ufree.length,target:Vfree.length,den:D,Ufree,total:U.length,...(returnBasis?{basis:B}:{})};
}
function extraColon(cell){
 const {coeff,source:n,target:d,Ufree,total}=cell,gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;};
 const norm=r=>{let g=r.reduce(gcd,0n);return g>1n?r.map(v=>v/g):r;};const all=[];
 for(let a=0;a<coeff.length;a++)for(let b=a;b<coeff.length;b++){
  const S=coeff.slice(a,b+1).reduce((s,T)=>s.map((r,i)=>r.map((v,j)=>v+T[i][j])));
  const basis=[];for(let i=0;i<n;i++){
   let r=[...S[i],...Array.from({length:n},(_,j)=>i===j?1n:0n)];
   for(let k=0;k<d;k++)if(r[k]&&basis[k]){const x=r[k],y=basis[k][k],g=gcd(x,y);r=norm(r.map((z,j)=>z*(y/g)-basis[k][j]*(x/g)));}
   const k=r.slice(0,d).findIndex(x=>x);if(k>=0){basis[k]=norm(r);continue;}
   const v=Array(total).fill(0n);Ufree.forEach((j,h)=>v[j]=r[d+h]);all.push(v);
  }
 }
 return all;
}
function projectiveAlgebra(cell){
 const {coeff,source:n,target}=cell;if(n!==target)throw Error('positive-dimensional cubic fiber');
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;};
 const normalize=r=>{let g=0n;for(const x of r){g=gcd(g,x);if(g===1n)break;}if(g>1n)r=r.map(x=>x/g);return r.find(x=>x)<0n?r.map(x=>-x):r;};
 function basis(rows,cols){const a=Array(cols).fill(null);
  function clear(r,p,k){const g=gcd(r[k],p[k]),u=p[k]/g,v=r[k]/g;return normalize(r.map((x,j)=>x*u-p[j]*v));}
  for(let r of rows){for(let i=0;i<cols;i++)if(r[i]&&a[i])r=clear(r,a[i],i);const k=r.slice(0,cols).findIndex(x=>x!==0n);if(k<0)continue;
   r=normalize(r);for(let j=0;j<cols;j++)if(a[j]?.[k])a[j]=clear(a[j],r,k);a[k]=r;}return a;
 }
 const eye=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n));
 const apply=(M,v)=>M.map(r=>r.reduce((s,x,i)=>s+x*v[i],0n)),transpose=A=>A[0].map((_,i)=>A.map(r=>r[i]));
 function combine(list,w){return list[0].map((r,i)=>r.map((_,j)=>list.reduce((a,M,k)=>a+w[k]*M[i][j],0n)));}
 let inverse=null,den=0n,weights;
 for(const trial of [1,2,3,4,5,6,7,8,9,10,11,12,0]){
  weights=coeff.map((_,i)=>BigInt(trial)**BigInt(i));const L=combine(coeff,weights);
  const E=basis(L.map((v,i)=>[...v,...eye[i]]),n);
  if(E.some(r=>!r))continue;den=E.reduce((d,r,i)=>d/gcd(d,r[i])*r[i],1n);
  inverse=E.map((r,i)=>r.slice(n).map(x=>x*(den/r[i])));break;
 }if(!inverse)throw Error('no invertible positive normalization');
 let M=coeff.map(C=>transpose(transpose(inverse).map(v=>apply(C,v))));
 const common=M.flat(2).reduce(gcd,den);M=M.map(T=>T.map(r=>r.map(x=>x/common)));den/=common;
 let space=eye,history=[];
 for(let start=0;start<M.length;start++)for(let end=start;end<M.length;end++){
  const S=combine(M,M.map((_,i)=>BigInt(i>=start&&i<=end)));
  for(let k=0;k<n&&space.length;k++){
   const next=basis(space.map(v=>apply(S,v)),n).filter(v=>v);
   if(next.length>space.length)throw Error('rank increased');space=next;
   
  }history.push(space.length);
 }
 const piv=space.map(v=>v.findIndex(x=>x!==0n));
 function restrict(T){return transpose(space.map(v=>{const w=apply(T,v);return piv.map((j,i)=>[w[j],space[i][j]]);}));}
 if(!space.length)return {rank:0,history};
 const R=M.map(restrict);let d=1n;for(const T of R)for(let v of T)for(let [x,y] of v){y/=gcd(x,y);d=d/gcd(d,y)*y;}
 const A=R.map(T=>T.map(v=>v.map(([x,y])=>x*d/y)));
 for(let k=0;k<M.length;k++)for(let i=0;i<space.length;i++){
   const lhs=apply(M[k],space[i]).map(z=>d*z),rhs=Array(n).fill(0n);for(let j=0;j<space.length;j++)for(let v=0;v<n;v++)rhs[v]+=A[k][j][i]*space[j][v];
   if(lhs.some((x,j)=>x!==rhs[j]))throw Error('subspace is not invariant');
 }
 return {rank:space.length,history,weights,den:den*d,A};
}
function normalizeByLargest(t){
 const A=t.A.map(M=>M.map(r=>r.map(BigInt))),n=t.rank,
 gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;};
 const S=A.reduce((l,r)=>l.map((v,i)=>v.map((x,j)=>x+r[i][j])));
 const G=S.map((r,i)=>[...r,...S.map((_,j)=>i===j?1n:0n)]);
 for(let i=0;i<n;i++){let h=i;while(h<n&&!G[h][i])h++;if(h===n)throw Error('vanishing diameter');[G[i],G[h]]=[G[h],G[i]];
 for(let j=0;j<n;j++)if(j!==i&&G[j][i]){const a=G[j][i],b=G[i][i],g=gcd(a,b);
 let v=G[j].map((x,k)=>x*(b/g)-G[i][k]*(a/g)),s=v.reduce(gcd,0n);G[j]=v.map(x=>x/s);}}
 let den=G.reduce((d,r,i)=>d/gcd(d,r[i])*r[i],1n);if(den<0n)den=-den;const inv=G.map((v,i)=>v.slice(n).map(x=>x*(den/v[i])));
 const B=A.map(M=>M.map(r=>inv[0].map((_,j)=>r.reduce((s,x,k)=>s+x*inv[k][j],0n))));
 let g=B.flat(2).reduce(gcd,den);return {rank:n,weights:A.map(()=>1),den:den/g,A:B.map(M=>M.map(r=>r.map(x=>x/g)))};
}
function spectralRecord(t){
 const n=t.rank,d=t.A.length,A=t.A.map(M=>M.map(r=>r.map(BigInt))),den=BigInt(t.den);
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;};
 const frac=(a,b)=>{const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g];};
 const matprod=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((v,x,k)=>v+x*b[k][j],0n)));
 const eye=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n));
 const add=(a,b)=>a.map((r,i)=>r.map((x,j)=>x+b[i][j]));
 const old=A.map((_,i)=>A.slice(0,i+1).reduce(add));
 function char(M){let acc=eye,b=[1n];for(let k=1;k<=n;k++){acc=matprod(M,acc);let c=-acc.reduce((v,r,i)=>v+r[i],0n);if(c%BigInt(k))throw Error('nonintegral char');c/=BigInt(k);b.push(c);for(let i=0;i<n;i++)acc[i][i]+=c;}if(acc.flat().some(Boolean))throw Error('Cayley-Hamilton');return b.reverse();}
 function canon(r){const g=r.reduce(gcd,0n);return !g?r:r.map(x=>x/g);}
 function solve(cols,values){const basis=[];for(let k=0;k<n*n;k++){let r=[...cols.map(c=>c[k]),...values.map(v=>v[k])];for(let i=0;i<n;i++)if(r[i]&&basis[i]){let p=basis[i],u=r[i],v=p[i],g=gcd(u,v);r=canon(r.map((x,j)=>x*(v/g)-p[j]*(u/g)));}let h=r.slice(0,n).findIndex(x=>x);if(h<0){if(r.slice(n).some(Boolean))return null;continue;}
    for(let j=0;j<n;j++)if(basis[j]?.[h]){const p=basis[j],a=p[h],b=r[h],g=gcd(a,b);basis[j]=canon(p.map((x,k)=>x*(b/g)-r[k]*(a/g)));}basis[h]=r;
  }if(basis.filter(z=>z).length!==n)return null;return values.map((_,k)=>basis.map((r,j)=>frac(r[n+k],r[j])));}
 let candidates=[...old,...A];for(let t=1;t<=5;t++)candidates.push(old.reduce((m,S,i)=>add(m,S.map(r=>r.map(v=>v*(BigInt(i+t)**BigInt(t))))),eye.map(r=>r.map(()=>0n))));
 for(let ci=0;ci<candidates.length;ci++){const M=candidates[ci],powers=[eye];for(let j=1;j<n;j++)powers.push(matprod(M,powers.at(-1)));
  const solveP=solve(powers.map(T=>T.flat()),old.map(T=>T.flat()));if(!solveP)continue;
  const f=canon(char(M).map((v,k)=>v*den**BigInt(k)));
  const polys=solveP.map(r=>r.map(([a,b],i)=>frac(a*den**BigInt(i),b*den)));
  return {ci,weights:t.weights, f:f.map(String),polys:polys.map(r=>r.map(([a,b])=>b===1n?String(a):a+'/'+b))};
 }throw Error('no primitive discriminant');
}
module.exports={fullGramRows,rowCone,algebraMatrices,extraColon,projectiveAlgebra,normalizeByLargest,spectralRecord};
