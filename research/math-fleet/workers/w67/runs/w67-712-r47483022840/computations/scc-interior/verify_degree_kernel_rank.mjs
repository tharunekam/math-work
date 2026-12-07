const gcd=(a,b)=>{if(a<0n)a=-a;while(b){const r=a%b;a=b;b=r;}return a;};
function frac(a,b=1n){if(b<=0n)throw Error("denominator");const d=gcd(a,b);return [a/d,b/d];}
const plus=(a,b)=>frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),minus=(a,b)=>frac(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),times=(a,b)=>frac(a[0]*b[0],a[1]*b[1]),over=(a,b)=>frac(a[0]*b[1],a[1]*b[0]),sq=a=>times(a,a),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],zero=frac(0n),one=frac(1n),two=frac(2n);
const sum=(a,f)=>a.reduce((v,x,i)=>v+f(x,i),0n);
let cases=0,nondegenerate=0,positive=0,exact=0;
for(const [n,m] of [[2,2],[2,3],[3,2],[3,3],[3,4]])for(let mask=0;mask<2**(n*m);mask++)for(let seed=0;seed<3;seed++){
 const p=Array.from({length:n},(_,i)=>BigInt(1+(3*i+seed+i*seed)%4)),q=Array.from({length:m},(_,j)=>BigInt(1+(j+seed+2*j*seed)%4));
 const A=sum(p,v=>v),B=sum(q,v=>v),P=A*B,X=p.map((_,i)=>q.map((_,j)=>Boolean(mask&(1<<(m*i+j)))));
 const u=X.map(row=>sum(q,(w,j)=>row[j]?w:-w)),v=q.map((_,j)=>sum(p,(w,i)=>X[i][j]?w:-w)),t=sum(p,(w,i)=>w*u[i]);
 const mu=frac(t,P),alpha=frac(sum(p,(w,i)=>w*(A*u[i]-t)**2n),A*P*P),beta=frac(sum(q,(w,j)=>w*(B*v[j]-t)**2n),B*P*P);
 const h=plus(alpha,beta),mu2=sq(mu),v0=minus(one,mu2);
 let Q=0n;for(let i=0;i<n;i++)for(let k=0;k<i;k++)for(let j=0;j<m;j++)for(let l=0;l<j;l++)if(X[i][j]===X[k][l]&&X[i][l]===X[k][j]&&X[i][j]!==X[i][l])Q+=p[i]*p[k]*q[j]*q[l];
 if(alpha[0]&&beta[0]){
  const core=sum(p,(pi,i)=>pi*sum(q,(qj,j)=>qj*(X[i][j]?1n:-1n)*(A*u[i]-t)*(B*v[j]-t))),C=frac(core,P**3n),k2=over(sq(C),times(alpha,beta));
  const gamma=minus(minus(one,mu2),h),remainder=minus(gamma,k2);if(!le(zero,remainder))throw Error("lost Gram variance");
  const eff=Math.min(n-2,m-2)+Number(n>2)+Number(m>2);if(eff===0&&remainder[0])throw Error("two by two remainder");
  const charge=eff?over(sq(remainder),frac(BigInt(eff))):zero;
  const lower=plus(plus(sq(v0),plus(sq(alpha),sq(beta))),plus(minus(plus(sq(k2),times(two,times(h,k2))),times(two,times(v0,h))),plus(times(frac(4n),times(mu,C)),charge)));
  const actual=frac(32n*Q,P*P);if(!le(lower,actual))throw Error("four-block rank test");if(le(actual,lower))exact++;if(charge[0])positive++;nondegenerate++;
 }cases++;
}
console.log(JSON.stringify({cases,nondegenerate,positive,exact},null,2));
