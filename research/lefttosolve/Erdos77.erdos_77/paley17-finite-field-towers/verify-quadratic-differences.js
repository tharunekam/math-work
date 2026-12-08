'use strict';

function rk(A,p){let a=A.map(r=>r.map(c=>(c%p+p)%p)),m=a.length,n=a[0]?.length||0,r=0,ps=[];for(let j=0;j<n;j++){let i=r;while(i<m&&!a[i][j])i++;if(i===m)continue;[a[r],a[i]]=[a[i],a[r]];let inv=1;while(a[r][j]*inv%p!==1)inv++;a[r]=a[r].map(x=>x*inv%p);for(let l=0;l<m;l++)if(l!==r&&a[l][j]){let q=a[l][j];a[l]=a[l].map((x,t)=>(x-q*a[r][t]+p*p)%p);}ps.push(j);r++;}const K=[];for(let j=0;j<n;j++)if(!ps.includes(j)){let v=Array(n).fill(0);v[j]=1;ps.forEach((c,i)=>v[c]=(p-a[i][j])%p);K.push(v);}return {r,ps,K};}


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

function checkQuadraticAtEleven(diag,p,point,germ){const V=Array.from({length:17},(_,i)=>i),sq=new Set([1,2,4,8,9,13,15,16]),norm=(a,q)=>(a%q+q)%q;
const A=V.map(i=>V.map(j=>i===j?diag[i]:Number(sq.has((j-i+17)%17))));const R=rk(A,p),P=R.ps,J=V.filter(i=>!P.includes(i)),K=R.K;
function evaluate(z,m){const H=A.map((r,i)=>r.map((w,j)=>i===j?norm(w+z[i],m):w));const Q=P.concat(J),M=Q.map(i=>Q.map(j=>H[i][j]));
for(let t=0;t<P.length;t++){let k=t;while(k<P.length&&M[k][t]%p===0)k++;if(k===P.length)throw Error('no unit pivot');
[M[k],M[t]]=[M[t],M[k]];let u=1;while(M[t][t]*u%m!==1)u++;
for(let j=t+1;j<Q.length;j++)M[t][j]=M[t][j]*u%m;
for(let i=t+1;i<Q.length;i++){const c=M[i][t];for(let j=t+1;j<Q.length;j++)M[i][j]=norm(M[i][j]-c*M[t][j],m);}}
return J.flatMap((_,i)=>J.slice(i).map((_,j)=>M[P.length+i][P.length+i+j]));}

const ell = point.left[0], tangent = rk(point.L,p).K, zero = V.map(()=>0);
const q = p*p*p, B = evaluate(zero,q), invTwo = (p+1)/2;
const polar = germ.polar, counts=Array(p).fill(0);
for (let i=0; i<p**3; i++) {
  const u = [i%p, Math.floor(i/p)%p, Math.floor(i/(p*p))];
  const w = V.map(j=>norm(u.reduce((a,x,k)=>a+x*tangent[k][j],0),p));
  const plus = evaluate(w.map(x=>p*x),q), minus = evaluate(w.map(x=>-p*x),q);
  const terms = plus.map((x,k)=>{
    const y = norm(x+minus[k]-2*B[k],q);
    if(y%(p*p)) throw Error('nonquadratic residue');
    return norm(y/(p*p)*invTwo,p);
  });
  const form = norm(terms.reduce((a,v,k)=>a+v*ell[k],0),p);
  const predicted=norm(u.reduce((a,v,j)=>a+v*polar[j].reduce((a,v,k)=>a+v*u[k],0),0)*invTwo,p);
  if (form!==predicted) throw Error('quadratic obstruction differs');
  counts[form]++;
}
return {prime:p, points:p**3, residueModulus:q, fullValueCounts:counts};
}

const point=finiteSchur([5,5,4,7,4,4,0,7,7,7,7,0,4,4,7,4,5],11);
console.log(JSON.stringify(checkQuadraticAtEleven(point.diag,11,point,quadraticSchur(point)),null,2));
