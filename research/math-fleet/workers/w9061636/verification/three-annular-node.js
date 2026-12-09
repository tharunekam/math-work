'use strict';
// Z/3^7[i,k]/(i²+1,k⁴-3); delta=k².
const M=2187n,half=(M+1n)/2n,mod=x=>(x%M+M)%M;
const g=(a,b=0)=>[mod(BigInt(a)),mod(BigInt(b))],ga=([a,b],[c,d])=>g(a+c,b+d),gm=([a,b],[c,d])=>g(a*c-b*d,a*d+b*c);
const z=()=>Array.from({length:4},()=>g(0)),u=(a,b=0)=>[g(a,b),g(0),g(0),g(0)],one=u(1),I=u(0,1),k=z();k[1]=g(1);
const add=(a,b)=>a.map((x,i)=>ga(x,b[i])),neg=a=>a.map(([x,y])=>g(-x,-y)),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=z();for(let i=0;i<4;i++)for(let j=0;j<4;j++){let x=gm(a[i],b[j]),n=i+j;if(n>=4){n-=4;x=gm(g(3),x);}c[n]=ga(c[n],x);}return c;};
const eq=(a,b)=>a.every((x,i)=>x.every((v,j)=>v===b[i][j])),sq=x=>mul(x,x),d=sq(k),prod=xs=>xs.reduce(mul,one);
let tests=0,iterations=0;
for(let n=-8;n<=8;n++)for(let j=-5;j<=5;j++){
 const a=[u(n,1),u(1,j),u(-j,n)],b=[u(j,2),u(2,n),u(n+j,-1)];
 const Q=prod([...a.map(x=>sub(one,mul(d,x))),...b.map(x=>add(one,mul(d,x)))]);
 let h=z(),D=sub(Q,one);for(let l=0;l<20;l++){h=mul(u(half),sub(D,sq(h)));iterations++;}
 const q=add(one,h),V=mul(I,q),F=prod([...a.map(x=>sub(one,mul(d,x))),...b.map(x=>sub(neg(one),mul(d,x)))]);
 if(!eq(sq(q),Q)||!eq(sq(V),F))throw Error('Hensel square or generic curve');
 const s=neg(mul(I,k)),t=mul(I,k);
 if(!eq(mul(s,V),mul(q,k))||!eq(mul(t,V),neg(mul(q,k)))||!eq(sq(s),neg(d))||!eq(sq(t),neg(d))||!eq(mul(s,t),d))throw Error('node coordinates');
 tests++;
}
console.log(JSON.stringify({base:'Z/3^7[i,k]/(i^2+1,k^4-3)',annularExamples:tests,fixedPointIterations:iterations,coverNode:'s1*s2=k^2',baseNode:'u1*u2=3'}));
