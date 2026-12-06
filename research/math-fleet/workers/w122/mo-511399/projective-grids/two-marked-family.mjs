import {pathToFileURL} from 'node:url';
const Z=BigInt,abs=x=>x<0n?-x:x;
function gcd(x,y){x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x}
function lcm(x,y){return x/gcd(x,y)*y}
function R(x,y=1n){if(!y)throw Error('infinity');if(y<0n){x=-x;y=-y}let d=gcd(x,y);return [x/d,y/d]}
function add(a,b){return R(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}function mul(a,b){return R(a[0]*b[0],a[1]*b[1])}function sub(a,b){return R(a[0]*b[1]-a[1]*b[0],a[1]*b[1])}function div(a,b){return R(a[0]*b[1],a[1]*b[0])}function neg(a){return [-a[0],a[1]]}function cmp(a,b){let t=a[0]*b[1]-a[1]*b[0];return t<0n?-1:t>0n?1:0}function sq(a){return [a[0]*a[0],a[1]*a[1]]}
const zero=R(0n),one=R(1n);function root(n){if(n<2n)return n;let x=1n<<Z((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function familyParams(P,Q,I,J){let s=R(Z(P),Z(Q)),h=R(Z(I),Z(J)),r=sq(s),D0=sub(r,one),k=mul(D0,sq(h));if(!cmp(k,one))return null;let m=div(mul(R(2n),mul(s,h)),sub(k,one)),n=div(mul(m,mul(sub(one,r),add(k,one))),mul(R(2n),mul(r,k)));let a0=Z(P*P-Q*Q),rt=1n;for(let p=2n;p*p<=a0;p++)while(a0%(p*p)===0n){a0/=p*p;rt*=p}let K=a0,F=mul(R(rt,Z(Q)),h),L=mul(F,m),M=mul(F,n),den=lcm(L[1],M[1]),AA=L[0]*(den/L[1])*k[1],BB=-M[0]*(den/M[1]),gg=gcd(AA,den);if(BB%gg)return null;let d=den/gg,C=AA/gg,T=BB/gg;let x=C,y=d,u=1n,v=0n;while(y){let z=x/y;[x,y]=[y,x-z*y];[u,v]=[v,u-z*v]}if(x<0n)u=-u;let f=d===1n?0n:(u*T%d+d)%d;let first=f*k[1],step=d*k[1];if(first<=1n)first+=(2n-first+step-1n)/step*step;return {r,k,m,n,K,F,L,M,first,step,key:[P,Q,I,J]}}
function pool(A,B,C,bases,rad){
let ca=A*B*C,cb=A*B+B*C+C*A,cc=A+B+C;
function plus(P,Q){if(!P)return Q;if(!Q)return P;let [x,y]=P,[u,v]=Q,m;if(!cmp(x,u)){if(cmp(y,v)||!y[0])return null;m=div(add(add(mul(R(3n*ca),sq(x)),mul(R(2n*cb),x)),R(cc)),mul(R(2n),y))}else m=div(sub(y,v),sub(x,u));let z=sub(sub(div(sub(sq(m),R(cb)),R(ca)),x),u);return [z,sub(mul(m,sub(x,z)),y)]}
let roots=[A,B,C].map(a=>R(-1n,a)),gen=bases.map(n=>{let y=(1n+A*n)*(1n+B*n)*(1n+C*n),Y=root(y);if(Y*Y!==y)throw Error('base');return [R(n),R(Y)]});
let pts=new Map;
const multiples=gen.map(base=>{
  const row=[null];
  for(let n=1;n<=rad;n++)row.push(plus(row[n-1],base));
  return row;
});
function visit(P,remaining,start){
  if(P)pts.set(String(P[0]),P[0]);
  for(let i=start;i<gen.length;i++){
    for(let n=1;n<=remaining;n++){
      const Q=multiples[i][n];
      if(!Q)continue;
      visit(plus(P,Q),remaining-n,i+1);
      if(P)visit(plus(P,[Q[0],neg(Q[1])]),remaining-n,i+1);
    }
  }
}
visit(null,rad,0);
let marks=new Set;function mark(x){if(x[1]!==1n||x[0]<=0n)return;let n=x[0],y=(1n+A*n)*(1n+B*n)*(1n+C*n);if(root(y)**2n!==y)throw Error('chord');marks.add(String(n))}
for(let x of pts.values()){mark(x);for(let i=0;i<3;i++){let g=sub(x,roots[i]);if(!g[0])continue;let z=add(roots[i],div(mul(sub(roots[i],roots[(i+1)%3]),sub(roots[i],roots[(i+2)%3])),g));mark(z)}}return [...marks].sort((a,b)=>Z(a)<Z(b)?-1:1)}
function paramBatch(Pmax,Imax,Jmax,N,rad,plo,phi){let count=0,qcount=0,hist={},hits=[],fa=[],seen=new Set;let simple=(a,b)=>gcd(Z(a),Z(b))===1n;for(let P=2;P<=Pmax;P++){if(P<plo||P>phi)continue;for(let Q=1;Q<P;Q++)if(simple(P,Q))for(let I=1;I<=Imax;I++)for(let J=1;J<=Jmax;J++)if(simple(I,J)){let f=familyParams(P,Q,I,J);if(!f)continue;let per=0,Ss=0;
for(let i=0,z=f.first;i<N;i++,z+=f.step){let a=z-1n,b=f.k[0]*z/f.k[1]-1n,v=add(mul(f.L,R(z)),f.M);if(v[1]!==1n)throw Error('lattice');let c=f.K*v[0]**2n-1n;if(a<=0n||b<=0n||c<=0n||a===b||b===c||a===c)continue;let g=gcd(a,gcd(b,c)),q=mul(R(g),f.r);if(q[1]!==1n)continue;let abc=[a/g,b/g,c/g].sort((a,b)=>a<b?-1:1),key=String(abc);if(seen.has(key))continue;seen.add(key);let ms=pool(...abc,[0n,g,q[0]],rad);count++;if(ms.length>=3)per++;if(ms.length>=4)Ss++;hist[ms.length]=(hist[ms.length]||0)+1;if(ms.length>=4)hits.push({abc:abc.map(String),ms,params:[P,Q,I,J],z:String(z)});}
if(per)fa.push([P,Q,I,J,per,Ss]);qcount++}}return {count,qcount,hist,hits,fa}}function extraRows(f){let W0=div(sub(f.r,one),f.r),ref=div(mul(W0,sq(add(f.k,one))),R(4n));let ds=[div(ref,sq(f.k)),ref].filter(w=>cmp(w,one)<0).map(w=>div(one,sub(one,w)));return ds.filter(d=>abs(f.k[0]-f.k[1])%lcm(d[1],f.r[1])===0n)}
function reducedPeriods(f,d){let den=lcm(d[1],f.r[1]),G=gcd(f.step,den),a=f.step/G,b=den/G,c=1n-f.first;if(c%G)return null;function inverse(a,b){let x=a,y=b,u=1n,v=0n;while(y){let k=x/y;[x,y]=[y,x-k*y];[u,v]=[v,u-k*v]}return u}let N=b===1n?0n:(inverse(a,b)*(c/G)%b+b)%b,first=f.first+f.step*N,step=f.step*b;let v=add(mul(f.L,R(first)),f.M),V=mul(f.L,R(step));if(v[1]!==1n||V[1]!==1n)throw Error('congruence');return {first,step,v:v[0],V:V[0],den}}
function familyDirections(Pmax,Imax,Jmax){let n=0,good=0,multi=0,Zs=[];for(let P=2;P<=Pmax;P++)for(let Q=1;Q<P;Q++)if(gcd(Z(P),Z(Q))===1n)for(let I=1;I<=Imax;I++)for(let J=1;J<=Jmax;J++)if(gcd(Z(I),Z(J))===1n){let f=familyParams(P,Q,I,J);if(!f||abs(f.k[0]-f.k[1])%f.r[1])continue;n++;let ds=extraRows(f).map(d=>{let p=reducedPeriods(f,d);if(!p)return null;return [d,p]}).filter(Boolean);if(!ds.length)continue;good++;if(ds.length===2)multi++;Zs.push({p:[P,Q,I,J],ds:ds.map(([d,v])=>d.map(String))})}return {n,good,multi,rows:Zs}}const mtables=[64,63,65,187,23,29,31,37,41,43,47,53,59,61,67,71].map(p=>{let sq=new Uint8Array(p);for(let x=0;x<p;x++)sq[x*x%p]=1;return[p,sq]});
function midFamily(Pmax,cap,lo,hi){let passed=0,trials=0,bounds=0,good=[],fam=0;for(let q of [1,2])for(let m of(q===1?[1,2]:[1]))for(let p=Math.max(lo,q+1);p<=Math.min(hi,Pmax);p++){if(gcd(Z(p),Z(q))!==1n||((p+q)*m*q)%2)continue;let n=p-q,u=m*q*q,delta=2/(m*q),h=p+q,r0=0,step=0;for(let a=1;a<=2*n;a++){if((h*a+delta)%n)continue;if(!r0)r0=a;else {step=a-r0;break}}if(!r0||!step)continue;fam++;let A=Z(4*p),B=Z(m*q*(p+q)**2),C=Z(2*p),D=Z(m*p*p*(p+q));let row=mtables.map(([ell,sq])=>{let mod=Z(ell),a=Number((A+B*Z(r0))%mod),b=Number(B*Z(step)%mod),c=Number((C+D*Z(r0))%mod),d=Number(D*Z(step)%mod),valid=new Uint8Array(ell);for(let j=0;j<ell;j++)valid[j]=sq[2*((a+b*j)%ell)*((c+d*j)%ell)%ell];let words=new Uint32Array(ell);for(let w=0;w<ell;w++)for(let j=0;j<32;j++)if(valid[(w*32+j)%ell])words[w]|=1<<j;return{ell,words}});
let pos=Array(row.length).fill(0),N=Math.floor((cap-r0)/step)+1;trials+=N;for(let w=0;32*w<N;w++){let bits=-1;for(let i=0;i<row.length;i++){bits&=row[i].words[pos[i]];if(++pos[i]===row[i].ell)pos[i]=0}while(bits){let low=bits&-bits,j=32*w+31-Math.clz32(low);bits=(bits^low)>>>0;if(j>=N)continue;let a=Z(r0+j*step),X=2n*(A+B*a)*(C+D*a);passed++;if(root(X)**2n!==X)continue;
let b=(Z(h)*a+Z(delta))/Z(n),num=Z(h)*(1n+Z(p*m*q)*a)**2n-Z(n),den=Z(u*n);if(num%den)continue;let c=num/den,g=gcd(a,gcd(b,c)),abc=[a/g,b/g,c/g],base=[0n,Z(u)*g,Z(m*p*p)*g,Z((p+q)*m*q/2)*g],marks=pool(...abc,base,4);bounds++;good.push({p,q,m,a:String(a),abc:abc.map(String),marks})}}}return{fam,trials,passed,bounds,good}}
export {pool, R, add, mul, sub, div, neg, cmp, sq, root, lcm};
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
const [p=250, a=30000000] = process.argv.slice(2).map(Number);
console.log(JSON.stringify(midFamily(p,a,2,p)));
}
