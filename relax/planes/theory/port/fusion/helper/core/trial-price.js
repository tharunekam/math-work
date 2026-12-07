'use strict';
function price(natural,L,graph,x0,mode="odd"){
 const even=mode==="even",ln=even?57n:1n,ld=even?250n:2n;
 const n=natural.n,N=BigInt(n),Q=10n**12n,den=N*N*Q*Q,c=natural.scale.map(BigInt),u=natural[even?"w":"u"].map(BigInt),x=x0.map(BigInt);
 const abs=a=>a<0n?-a:a, max=(a,b)=>a>=b?a:b, ce=(a,b)=>a/b+(a%b>0n?1n:0n),fl=(a,b)=>-ce(-a,b),sum=a=>a.reduce((s,t)=>s+t,0n),sq=a=>sum(a.map(x=>x*x)),size=a=>a.reduce((s,t)=>max(s,abs(t)),0n);
 function rt(a){let l=0n,h=1n;while(h*h<a)h*=2n;while(h-l>1n){let b=(h+l)/2n;if(b*b>=a)h=b;else l=b;}return !a?0n:h;}
 if(n!==47||u.length!==n||x.length!==n||c.length!==n||u.some((v,i)=>v!==(even?u[n-1-i]:-u[n-1-i]))||x.some((v,i)=>v!==x[n-1-i])||c.some((v,i)=>v!==c[n-1-i]))throw Error('47 reflected trial');
 function interval(M,D,sgn=1n,err=20n){return ce(sgn*sum(M)*Q+err*sum(M.map(abs)),D);}
 const all=[],ru=[],rx=[];
 for(let i=0;i<n;i++){
  const a=[],b=[];for(let j=0;j<n;j++){const t=c[i]*c[j]*BigInt(Math.abs(i-j));all.push(-t*u[i]*u[j]);a.push(-t*u[j]);b.push(t*x[j]);}
  const ulo=-interval(a,den*Q,-1n),uhi=interval(a,den*Q),xlo=-interval(b,den*Q,-1n),xhi=interval(b,den*Q);
  ru.push(ce(max(abs(ld*ulo-ln*u[i]),abs(ld*uhi-ln*u[i])),ld));
  rx.push(ce(max(abs((x[i]+xlo)*Q-u[i]**2n),abs((x[i]+xhi)*Q-u[i]**2n)),Q));
 }
 const norm=sq(u),lo=-interval(all,den*Q*Q,-1n)-ce(ln*norm,ld*Q),hi=interval(all,den*Q*Q)-fl(ln*norm,ld*Q),fs=[];
 const coeff=Array.from({length:n},(_,d)=>Array.from({length:n-d},(_,i)=>c[i]*c[i+d]*(2n*ld*u[i]*u[i+d]+2n*ln*(x[i]+x[i+d])*Q)));
 for(const sign of [-1n,1n])fs.push((d,j)=>interval(coeff[d].map(v=>v*BigInt(j-d)),ld*den*Q*Q,sign));
 for(const vv of [Array(n).fill(Q),u,x])for(let i=0;i<n/2;i++)for(const sign of [-1n,1n])fs.push((d,j)=>interval([i-d,i+d].filter(k=>k>=0&&k<n).map(k=>c[i]*c[k]*vv[k]*BigInt(j-d)),den*Q,sign));
 for(let i=0;i<n/2;i++)for(const sign of [-1n,1n])fs.push((d,j)=>interval([i-d,i+d].filter(k=>k>=0&&k<n).map(k=>c[i]*c[k]*(x[i]+x[k])*BigInt(j-d)),den*Q,sign));
 const sums=Array.from({length:n},(_,d)=>Array.from({length:n-d},(_,i)=>c[i]*c[i+d])),squares=sums.map(a=>a.map(v=>v*v)),rays=[];
 for(const sign of [-1n,1n])for(const t of [-300,-150,-75,-35,0,35,75,150,300])for(const g of [-100,-50,-20,0,15,40,80]){rays.push([Number(sign),t,g]);fs.push((d,j)=>{const dr=BigInt(j-d);
  return interval(coeff[d].map(z=>dr*z),ld*den*Q*Q,sign)+interval(squares[d].map(z=>2n*BigInt(t)*dr*dr*z),10000n*N*N*BigInt(L)*Q**4n,1n,41n)+interval(sums[d].map(z=>2n*BigInt(g)*dr*z),10000n*BigInt(L)*Q**2n);});}
 const a=[];for(let i=0;i<fs.length;i+=40)a.push(...graph.maximize(n,L,fs.slice(i,i+40)).best);
 let k=2;const norms=[];for(let i=0;i<4;i++){let h=0n;for(let j=0;j<n/2;j++){const w=max(a[k++],a[k++]);if(w<0n)throw Error('signed row');h+=(2*j===n-1?1n:2n)*w*w;}norms.push(rt(h));}
 const num=b=>{const v=Number(b);if(!Number.isSafeInteger(v))throw Error('integer output');return v;};
 const out=Object.fromEntries(Object.entries({sumU:abs(sum(u)),baseLo:lo,baseHi:hi,normLo:fl(norm,Q),normHi:ce(norm,Q),uMax:size(u),xMax:size(x),uResidual:rt(sq(ru)),xResidual:rt(sq(rx)),headLo:lo-a[1],headHi:hi+a[0],Eone:norms[0],Eu:norms[1],Ex:norms[2],H:norms[3]}).map(([name,b])=>[name,num(b)]));
 out.rays=rays.map((v,i)=>[...v,num(a[k+i])]);return out;
}
function adjoint(natural,mode){
 const n=natural.n,c=natural.scale.map(s=>Number(s)/1e12),u=natural[mode==="even"?"w":"u"].map(s=>Number(s)/1e12),A=c.map((v,i)=>[...c.map((w,j)=>v*w*Math.abs(i-j)/(n*n)+(i===j?1:0)),u[i]**2]);
 for(let j=0;j<n;j++){let k=j;for(let l=j+1;l<n;l++)if(Math.abs(A[l][j])>Math.abs(A[k][j]))k=l;[A[k],A[j]]=[A[j],A[k]];const t=A[j][j];if(!Number.isFinite(t)||t===0)throw Error('adjoint pivot');for(let i=j;i<=n;i++)A[j][i]/=t;for(let l=0;l<n;l++)if(l!==j){let a=A[l][j];for(let i=j;i<=n;i++)A[l][i]-=a*A[j][i];}}
 const x=A.map((v,i)=>Math.round((v[n]+A[n-1-i][n])*5e11));if(x.some(v=>!Number.isSafeInteger(v)))throw Error('adjoint integer');return x;
}
module.exports={price,adjoint};
