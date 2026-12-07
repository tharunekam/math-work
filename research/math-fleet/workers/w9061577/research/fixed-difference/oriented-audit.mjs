function rejectFlex(p,r,N=210768){
 const mod=x=>(x%p+p)%p,A=mod(6*(r%p)*(r%p)-2),n=N%p;
 // Infinity: j nonzero, z/j=A must be a root of t^3+2.
 if(mod(A*A*A+2)===0)return false;
 const by=Array.from({length:p},()=>[]);
 for(let z=0;z<p;z++)by[mod(z*z*z-z)].push(z);
 for(let j=0;j<p;j++)for(const z of by[mod(n-2*j*j*j-A*j)]){
   if(mod(6*A*j*j*z-6*j*z*z-18*n*j*z-2*j-A*A*z)===0)return false;
 }
 return true;
}
function flexClass(n,r,p,skip=0){
 const M=x=>(x%p+p)%p,inv=x=>{let a=M(x),b=p,u=1,v=0;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}if(a!==1)throw Error("nonunit");return M(u);};
 const A=M(6*r*r-2),N=M(24*n);
 let seed=null;for(let j=0;j<p&&!seed;j++)for(let z=0;z<p&&!seed;z++){
   if(M(2*j**3+z**3+A*j-z-N)!==0)continue;
   const v=M(3*z*z-1);if(!v)continue;
   const t=M(-(6*j*j+A)*inv(v)),q=M(6*j+3*z*t*t);if(q){if(skip>0){skip--;continue;}seed={j,z,v,t,q};}
 }if(!seed)return null;
 const {j,z,v,t,q}=seed,linear=M(6*z*t),quad=M(3*z);
 const a=M(quad*quad-4*v),b=M(2*linear*quad-12*t*v),
       c=M(linear*linear+2*q*quad-12*t*t*v),d=M(2*q*linear-4*M(t*t*t+2)*v);
 // Quartic y^2=a h^4+b h^3+c h^2+d h+q^2.  The base point (0,q)
 // is the identity; its tangent residual corresponds to (0,-q).
 const B=M(d*b-4*q*q*a),C=M(q*q*b*b+a*d*d-4*q*q*a*c),
       X=M(d*d*inv(4*q*q)-c),Y=M((-d*X-2*q*q*b)*inv(2*q));
 const rhs=x=>M(x*x*x+c*x*x+B*x+C);
 if(M(Y*Y-rhs(X)))throw Error("class is off the Jacobian");
 const shift=M(c*inv(3)),al=M(B-3*shift*shift),be=M(2*shift**3-B*shift+C);
 if(M(4*M(al**3)+27*M(be*be))===0)return null;
 const key=P=>P?1+P[0]*p+P[1]:0;
 function add(P,Q){
  if(!P)return Q;if(!Q)return P;const[x,y]=P,[u,w]=Q;
  if(x===u&&M(y+w)===0)return null;
  const m=x===u?M((3*x*x+2*c*x+B)*inv(2*y)):M((w-y)*inv(u-x)),h=M(m*m-c-x-u);
  return [h,M(m*(x-h)-y)];
 }
 const ys=Array.from({length:p},()=>[]),triples=new Set([0]);
 for(let y=0;y<p;y++)ys[y*y%p].push(y);
 let card=1;for(let x=0;x<p;x++)for(const y of ys[rhs(x)]){const Q=[x,y];card++;triples.add(key(add(add(Q,Q),Q)));}
 const flex=triples.has(key([X,Y])),direct=!rejectFlex(p,r,24*n);
 if(flex!==direct)throw Error("Jacobian class contradicts plane-Hessian test at "+[n,r,p]);
 return {p,r,n,flex,card,index:card/triples.size,seed,weierstrass:[c,B,C],classPoint:[X,Y],short:[al,be],shortPoint:[M(X+shift),Y]};
}
function sameClass(B,T){
 const p=B.p,M=x=>(x%p+p)%p;
 const iv=Array(p).fill(0);iv[1]=1;for(let i=2;i<p;i++)iv[i]=M(-Math.floor(p/i)*iv[p%i]);
 const [a,b]=B.short;function add(P,Q){
   if(!P)return Q;if(!Q)return P;const[x,y]=P,[u,w]=Q;
   if(x===u&&M(y+w)===0)return null;
   const k=x===u?M((3*x*x+a)*iv[M(2*y)]):M((w-y)*iv[M(u-x)]),t=M(k*k-x-u);
   return [t,M(k*(x-t)-y)];
 }
 const key=P=>P?1+p*P[0]+P[1]:0,three=new Set([0]),ys=Array.from({length:p},()=>[]);
 for(let y=0;y<p;y++)ys[M(y*y)].push(y);
 for(let x=0;x<p;x++)for(const y of ys[M(x*x*x+a*x+b)]){const Q=[x,y];three.add(key(add(add(Q,Q),Q)));}
 const [c,d]=T.short,[x,y]=T.shortPoint;
 for(let u=1;u===1;u++)if(M(M(u**4)*c)===a && M(M(M(u**3)**2)*d)===b){
   const K=[M(u*u*x),M(-M(u**3)*y)];if(three.has(key(add(B.shortPoint,K))))return true;
 }
 return false;
}
function canonicalRational(n,r,j,z){
  const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
  function Q(x){return Array.isArray(x)?x:[BigInt(x),1n]}
  const norm=(a,b)=>{if(!b)throw Error("zero denominator");const g=gcd(a,b)*(b<0n?-1n:1n);return[a/g,b/g]};
  const add=(...xs)=>xs.reduce((m,k)=>{const[a,b]=Q(m),[c,d]=Q(k);return norm(a*d+c*b,b*d)},Q(0));
  const mul=(...xs)=>xs.reduce((m,k)=>{const[a,b]=Q(m),[c,d]=Q(k);return norm(a*c,b*d)},Q(1));
  const div=(x,y)=>{const[a,b]=Q(x),[c,d]=Q(y);return norm(a*d,c*b)}, sq=x=>mul(x,x),cube=x=>mul(x,x,x),same=(x,y)=>{const[a,b]=Q(x),[c,d]=Q(y);return a*d===b*c};
  const A=6*r*r-2,N=24*n,v=add(mul(3,sq(z)),-1),t=div(add(mul(-6,sq(j)),-A),v),q=add(mul(6,j),mul(3,z,sq(t)));
  if(!same(add(mul(2,cube(j)),cube(z),mul(A,j),mul(-1,z)),N))throw Error("seed");
  const h=mul(6,z,t),h2=mul(3,z),a=add(sq(h2),mul(-4,v)),b=add(mul(2,h,h2),mul(-12,t,v)),c=add(sq(h),mul(2,q,h2),mul(-12,sq(t),v)),d=add(mul(2,q,h),mul(-4,add(cube(t),2),v));
  const B=add(mul(d,b),mul(-4,sq(q),a)),C=add(mul(sq(q),sq(b)),mul(a,sq(d)),mul(-4,sq(q),a,c));
  const X=add(div(sq(d),mul(4,sq(q))),mul(-1,c)),Y=div(add(mul(-1,d,X),mul(-2,sq(q),b)),mul(2,q));
  const U=div(add(X,div(c,3)),4),V=div(Y,8),alpha=6n*BigInt(A),beta= -2n*BigInt(A)**3n-27n*BigInt(N)**2n+4n;
  if(!same(sq(V),add(cube(U),mul(alpha,U),beta)))throw Error("bad Jacobian");
  return [U,V].map(x=>x.map(String));
}
const primes = [];
for (let p=5;p<=499;p++) {
  let prime=true;
  for (let q=2;q*q<=p;q++) if (p%q===0) prime=false;
  if (prime) primes.push(p);
}
let pairs=0,cyclicNonzero=0,fullNonzero=0;
for(let r=0;r<=40;r++)for(const p of primes.filter(p=>p<=137)){
  const first=flexClass(8782,r,p),second=flexClass(8782,r,p,1);
  if(!first||!second) continue;
  if(!sameClass(first,second))throw Error("origin-dependent class at "+[r,p]);
  ++pairs;
  if(!first.flex && first.index===3)++cyclicNonzero;
  if(!first.flex && first.index===9)++fullNonzero;
}
const controls=[];
for(const input of [[4,4,-107,135],[8,1,-4,7],[8782,84,12,-67],[8782,1274,1024,-2297]]){
  const [n,r]=input,global=canonicalRational(...input);
  let good=0,nonzero=0;
  for(const p of primes){
    const local=flexClass(n,r,p); if(!local) continue;
    const point=global.map(([a,d],i)=>{
      const num=Number(BigInt(a)%BigInt(p)),den=Number(BigInt(d)%BigInt(p));
      if(!den)return null;
      let inverse=1;
      while(den*inverse%p!==1)inverse++;
      return (p+num*inverse*(i?8:4)%p)%p;
    });
    if(point.includes(null)){
      if(!local.flex)throw Error("infinity contradicts local obstruction");
    }else if(!sameClass(local,{short:local.short,shortPoint:point})){
      throw Error("global reduction disagrees "+[n,r,p]);
    }
    ++good;if(!local.flex)++nonzero;
  }
  controls.push({input,good,nonzero});
}
console.log(JSON.stringify({pairs,cyclicNonzero,fullNonzero,controls}));
