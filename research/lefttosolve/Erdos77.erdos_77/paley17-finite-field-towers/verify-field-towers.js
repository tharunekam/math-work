'use strict';

function rk(A,p){let a=A.map(r=>r.map(c=>(c%p+p)%p)),m=a.length,n=a[0]?.length||0,r=0,ps=[];for(let j=0;j<n;j++){let i=r;while(i<m&&!a[i][j])i++;if(i===m)continue;[a[r],a[i]]=[a[i],a[r]];let inv=1;while(a[r][j]*inv%p!==1)inv++;a[r]=a[r].map(x=>x*inv%p);for(let l=0;l<m;l++)if(l!==r&&a[l][j]){let q=a[l][j];a[l]=a[l].map((x,t)=>(x-q*a[r][t]+p*p)%p);}ps.push(j);r++;}const K=[];for(let j=0;j<n;j++)if(!ps.includes(j)){let v=Array(n).fill(0);v[j]=1;ps.forEach((c,i)=>v[c]=(p-a[i][j])%p);K.push(v);}return {r,ps,K};}


function verifySevenExtension(prime) {
  const indices = n => Array.from({length:n}, (_,i) => i);
  const mod = x => (x % prime + prime) % prime;
  const q=prime*prime,Q=indices(q),fr=x=>x%prime,fi=x=>Math.floor(x/prime),fp=(a,b)=>mod(a)+prime*mod(b),sq=indices(prime).map(a=>a*a%prime),delta=indices(prime).find(x=>!sq.includes(x));
  const plus=Q.map(a=>Q.map(b=>fp(fr(a)+fr(b),fi(a)+fi(b)))),minus=Q.map(a=>Q.map(b=>fp(fr(a)-fr(b),fi(a)-fi(b)))),mul=Q.map(a=>Q.map(b=>fp(fr(a)*fr(b)+delta*fi(a)*fi(b),fr(a)*fi(b)+fi(a)*fr(b))));
  const inverse=Q.map(a=>a?Q.find(b=>mul[a][b]===1):0);
  const roots=Q.filter(a=>minus[minus[mul[a][a]][a]][4%prime]===0);
  if (roots.length !== 2) throw Error('The reduction requires two distinct roots');
  const vertices = indices(17);
  const residues = new Set(indices(8).map(j => (j+1)**2%17));
  const adjacent = (i,j) => Number(residues.has((i-j+17)%17));
  const size = mask => mask.toString(2).replaceAll('0','').length;
  const window = indices(7), remaining=vertices.slice(7);
  const selections = indices(1<<10).filter(s=>s<512 && size(s)===5);
  const exponents = indices(128).map(mask=>window.reduce((a,j)=>a+3**j*((mask>>j)&1),0));

  function determinant(input) {
    const a=input.map(row=>row.slice()); let answer=1;
    for(let j=0;j<a.length;j++) {
      let i=j; while(i<a.length && a[i][j]===0) i++;
      if(i===a.length) return 0;
      if(i!==j){[a[i],a[j]]=[a[j],a[i]];answer=minus[0][answer];}
      answer=mul[answer][a[j][j]];
      for(let k=j+1;k<a.length;k++) {
        const scale=mul[a[k][j]][inverse[a[j][j]]];
        if(scale) for(let l=j+1;l<a.length;l++) a[k][l]=minus[a[k][l]][mul[scale][a[j][l]]];
      }
    }
    return answer;
  }

  function insertRow(pivots, row) {
    while(row.size) {
      let leading=Infinity;
      for(const k of row.keys()) if(k<leading) leading=k;
      const value=row.get(leading), existing=pivots.get(leading);
      if(!existing) {
        const scale=inverse[value];
        for(const [k,c] of row) row.set(k,mul[c][scale]);
        pivots.set(leading,row);
        return;
      }
      for(const [k,c] of existing) {
        const next=minus[row.get(k)||0][mul[value][c]];
        if(next) row.set(k,next); else row.delete(k);
      }
    }
  }

  const basic=new Map();
  for(const mask of selections) {
    const rows=window.concat(remaining.filter((_,i)=>(mask>>i)&1));
    const cols=window.concat(remaining.filter((_,i)=>!((mask>>i)&1)));
    const polynomial=new Map();
    for(const corner of indices(128)) {
      const atCorner=determinant(rows.map(i=>cols.map(j=>i===j?roots[(corner>>i)&1]:adjacent(i,j))));
      if(atCorner && (size(corner)<3||size(corner)>4)) throw Error('spectral evaluation');
      if(atCorner) polynomial.set(exponents[corner],atCorner);
    }
    insertRow(basic,polynomial);
  }


  const full=new Map(),target=new Set();
  for(const shift of exponents) {
    for(const [mask,exponent] of exponents.entries()) {
      if(size(mask)===3||size(mask)===4) target.add(shift+exponent);
    }
    for(const base of basic.values()) {
      insertRow(full,new Map(Array.from(base,([i,c])=>[i+shift,c])));
    }
  }


  // Both Galois embeddings are tested on each principal four-set. Column
  // independence of a principal block suffices for surjective evaluation.
  let projectionMinors=0, singularPrincipals=0,failedRows=0;
  for(const mu of roots) for(const mask of indices(1<<17)) {
    if(size(mask)!==4) continue;
    const I=vertices.filter(i=>(mask>>i)&1);
    const data=I.map(i=>vertices.map(j=>minus[mul[17%prime][plus[adjacent(i,j)][i===j?mu:0]]][plus[8%prime][mu]]));
    const minor=data.map(r=>I.map(j=>r[j]));if(!determinant(minor))singularPrincipals++;
    const rspan=new Map();for(const r of data)insertRow(rspan,new Map(r.flatMap((v,j)=>v?[[j,v]]:[])));
    if(rspan.size!==4)failedRows++;projectionMinors++;
  }
  return {prime,delta,roots,failedRows,singularPrincipals,sevenSet:window,complementaryPartitions:selections.length,
    evaluatedCornerDeterminants:selections.length*128,baseRowRank:basic.size,
    squareFreeMultipliers:exponents.length,multihomogeneousMonomials:target.size,
    fullRowRank:full.size,fourSiteProjectionMinors:projectionMinors};
}


function finiteSchur(diag,p){const V=Array.from({length:17},(_,i)=>i),sq=new Set([1,2,4,8,9,13,15,16]),norm=(a,q)=>(a%q+q)%q;
const A=V.map(i=>V.map(j=>i===j?diag[i]:Number(sq.has((j-i+17)%17))));const R=rk(A,p),P=R.ps,J=V.filter(i=>!P.includes(i)),K=R.K;
function evaluate(z,m){const H=A.map((r,i)=>r.map((w,j)=>i===j?norm(w+z[i],m):w));const Q=P.concat(J),M=Q.map(i=>Q.map(j=>H[i][j]));
for(let t=0;t<P.length;t++){let k=t;while(k<P.length&&M[k][t]%p===0)k++;if(k===P.length)throw Error('no unit pivot');
[M[k],M[t]]=[M[t],M[k]];let u=1;while(M[t][t]*u%m!==1)u++;
for(let j=t+1;j<Q.length;j++)M[t][j]=M[t][j]*u%m;
for(let i=t+1;i<Q.length;i++){const c=M[i][t];for(let j=t+1;j<Q.length;j++)M[i][j]=norm(M[i][j]-c*M[t][j],m);}}
return J.flatMap((_,i)=>J.slice(i).map((_,j)=>M[P.length+i][P.length+i+j]));}
const L=K.flatMap((u,i)=>K.slice(i).map(w=>w.map((x,j)=>norm(x*u[j],p))));const base=evaluate(V.map(()=>0),p*p),e=base.map(x=>x/p);const left=rk(V.map(i=>L.map(row=>row[i])),p).K;
return {diag,p,rank:R.r,jac:rk(L,p).r,aug:rk(L.map((r,i)=>r.concat(e[i])),p).r,obstructions:left.map(t=>norm(t.reduce((a,c,i)=>a+c*e[i],0),p)),P,J,K,base,e,L,left};}

function quadraticSchur(b){const {diag,p,P,K,left,L}=b,ell=left[0],T=rk(L,p).K, sq=new Set([1,2,4,8,9,13,15,16]), n=P.length,mod=x=>(x%p+p)%p;
const A=P.map(i=>P.map(j=>i===j?diag[i]:Number(sq.has(mod17(j-i)))));function mod17(x){return(x+17)%17}
const A1=A.map((r,i)=>r.concat(P.map((_,j)=>Number(i===j))));
for(let k=0;k<n;k++){let i=k;while(i<n&&!A1[i][k])i++;if(i===n)throw Error('singular selected principal block');
[A1[k],A1[i]]=[A1[i],A1[k]];let v=1;while(A1[k][k]*v%p!==1)v++;A1[k]=A1[k].map(z=>z*v%p);for(let i=0;i<n;i++)if(i!==k){let c=A1[i][k];A1[i]=A1[i].map((x,j)=>mod(x-c*A1[k][j]));}}
const inv=A1.map(r=>r.slice(n)),V=diag.map((_,i)=>i);function Q(c){const t=V.map(i=>mod(c.reduce((a,v,k)=>a+v*T[k][i],0)));const U=K.map(w=>P.map(i=>mod(t[i]*w[i])));const f=U.flatMap((v,i)=>U.slice(i).map(w=>-v.reduce((a,x,j)=>a+x*inv[j].reduce((h,v,k)=>h+v*w[k],0),0)));return mod(f.reduce((a,v,i)=>a+v*ell[i],0));}
const d=T.length,I=T.map((_,i)=>T.map((_,j)=>Number(i===j)));const B=I.map(u=>I.map(v=>mod(Q(u.map((w,j)=>w+v[j]))-Q(u)-Q(v))));const rank=rk(B,p).r;const good={};let count=Array(p).fill(0);for(let z=0;z<p**d;z++){const c=T.map((_,i)=>Math.floor(z/p**i)%p),v=Q(c),grad=B.map(row=>mod(row.reduce((a,x,i)=>a+x*c[i],0)));if(grad.some(x=>x)){count[v]++;good[v]??={c,tangent:V.map(i=>mod(c.reduce((a,v,k)=>a+v*T[k][i],0))),form:v,gradient:grad};}}
return {p,rank,polar:B,constant:b.obstructions[0],count,good};}

function check() {
  const primes = [3,5,7,11,13,19,23,31];
  const rigidity = primes.map(verifySevenExtension);
  for (const x of rigidity) {
    if (x.baseRowRank !== 42 || x.fullRowRank !== 1989 || x.failedRows !== 0 ||
        x.fourSiteProjectionMinors !== 4760) throw new Error('spectral projection certificate');
  }
  const diagonal = [5,5,4,7,4,4,0,7,7,7,7,0,4,4,7,4,5];
  const point = finiteSchur(diagonal,11), germ = quadraticSchur(point);
  if (point.rank !== 12 || point.jac !== 14 || point.aug !== 15 ||
      germ.rank !== 3 || germ.count.some(x => x === 0)) throw new Error('11-adic tangent');
  const factorial = n => n === 0 ? 1n : BigInt(n) * factorial(n - 1);
  const degree = factorial(12) + factorial(11);
  const ok = f => {
    const q = 3n ** BigInt(f), left = q+1n-160n*degree;
    return left>0n && left*left>q*(degree-1n)**2n*(degree-2n)**2n;
  };
  if (ok(73) || !ok(74)) throw new Error('curve genus bound');
  return {rigidity, ordinaryFit: {prime: 11, diagonal, rank: point.rank, pivot: point.P,
    derivativeRank: point.jac, augmentedRank: point.aug, leftRelation: point.left[0],
    obstruction: point.obstructions[0], tangentBasis: rk(point.L,11).K,
    polar: germ.polar, polarRank: germ.rank, smoothValueCounts: germ.count,
    smoothWitnesses: germ.good}, effective: {degree: String(degree),
      smallestCertifiedExponent: 74, numberFieldDegreeBound: String(2n*factorial(11))}};
}
console.log(JSON.stringify(check(),null,2));
