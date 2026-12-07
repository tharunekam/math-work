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
 for(let u=1;u<p;u++)if(M(M(u**4)*c)===a && M(M(M(u**3)**2)*d)===b){
   const K=[M(u*u*x),M(-M(u**3)*y)];if(three.has(key(add(B.shortPoint,K))))return true;
 }
 return false;
}
const isPrime = p => { for (let i = 2; i*i <= p; ++i) if (p % i === 0) return false; return p >= 2; };
let checked = 0, twoDimensional = 0;
for (let r = 0; r <= 40; ++r) for (let p = 5; p <= 137; ++p) {
  if (!isPrime(p)) continue;
  const first = flexClass(8782,r,p);
  if (!first) continue;
  ++checked;
  if (!first.flex && first.index === 9) {
    const second = flexClass(8782,r,p,1);
    if (!second || !sameClass(first,second)) throw Error("Incompatible two-origin classes at "+[r,p]);
    ++twoDimensional;
  }
}
if (checked !== 1258 || twoDimensional !== 35) throw Error("Unexpected comparison count");
console.log(JSON.stringify({checked, twoDimensional}));
