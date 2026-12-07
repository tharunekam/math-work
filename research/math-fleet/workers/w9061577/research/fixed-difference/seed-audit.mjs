function checkInverse(n,r,j,z,degree=8){
  const gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c;}return a<0n?-a:a;};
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
  function addE(P,R){
   if(!P) return R; if(!R)return P; const [x,y]=P,[xx,yy]=R;
   if(same(x,xx)&&same(y,mul(-1,yy)))return null;
   const m=same(x,xx)?div(add(mul(3,sq(x)),alpha),mul(2,y)):div(add(yy,mul(-1,y)),add(xx,mul(-1,x)));
   const x2=add(sq(m),mul(-1,x),mul(-1,xx)),y2=add(mul(m,add(x,mul(-1,x2))),mul(-1,y));
   return[x2,y2];
 }
 function inverse(P){
  if(!P)return [Q(j),Q(z)];
  const x0=add(mul(4,P[0]),div(mul(-1,c),3)),w=mul(8,P[1]),den=add(sq(x0),mul(-4,sq(q),a));
  const u=div(add(mul(2,q,w),mul(d,x0),mul(2,sq(q),b)),den),tt=add(t,u);
  const y=add(div(add(mul(x0,sq(u)),mul(-1,d,u)),mul(2,q)),mul(-1,q));
  const h=div(add(y,mul(-6,j),mul(-3,z,sq(tt))),mul(2,add(2,cube(tt))));
  const J=add(j,h),Z=add(z,mul(tt,h));
  if(!same(add(mul(2,cube(J)),cube(Z),mul(A,J),mul(-1,Z)),N))throw Error("bad inverse");
  return[J,Z];
 }
 let pos=null,ints=[],wins=[],points=0;
 for(let k=0;k<=degree;k++){
  const opts=k?[[k,pos],[-k,[pos[0],mul(-1,pos[1])]]]:[[0,null]];
  for(const [m,P] of opts){const [j0,z0]=inverse(P);points++;
   if(j0[1]===1n && z0[1]===1n){ints.push([m,String(j0[0]),String(z0[0])]);if((j0[0]+BigInt(r))%2n && z0[0]%2n)wins.push([m,...[j0[0]+BigInt(r),j0[0]-BigInt(r),z0[0]].map(x=>String((x-1n)/2n))]);}
  }
  pos=addE(pos,[U,V]);
 }return {n,r,points,ints,wins};
}
const controls=[[4,4,-107,135],[8,1,-4,7],[8782,84,12,-67],[8782,102,[-534n,5n],[1052n,5n]],[8782,154,[-1721n,11n],[3423n,11n]],[8782,1274,1024,-2297]];
for(const args of controls)console.log(JSON.stringify(checkInverse(...args,5)));
