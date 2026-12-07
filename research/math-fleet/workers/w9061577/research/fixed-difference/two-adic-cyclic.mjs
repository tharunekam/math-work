import {pathToFileURL} from "node:url";
// A ball centred at c*2^s, known modulo 2^p. The zero centre means O(2^p).
const PREC=220;
const pow2=k=>1n<<BigInt(k);
function norm(c,s,p){if(c===0n)return {c:0n,s:0,p};while((c&1n)===0n){c>>=1n;s++;}if(s>=p)return {c:0n,s:0,p};const m=pow2(p-s);return {c:(c%m+m)%m,s,p};}
function invOdd(c,k){let u=1n;for(let bits=1;bits<k;bits*=2){const m=pow2(Math.min(bits*2,k));u=(u*(2n-c*u))&(m-1n);}return u;}
function ball(x){if(typeof x==="object" && !Array.isArray(x))return x;let [a,b]=(Array.isArray(x)?x:[x,1]).map(BigInt),s=0;if(!a)return norm(0n,0,PREC);while((a&1n)===0n){a>>=1n;s++;}while((b&1n)===0n){b>>=1n;s--;}return norm(a*invOdd(b,PREC),s,s+PREC);}
const val=x=>x.c===0n?x.p:x.s, eps=p=>norm(0n,0,p),neg=x=>{x=ball(x);return norm(-x.c,x.s,x.p)};
function add(...args){return args.map(ball).reduce((a,b)=>{const p=Math.min(a.p,b.p);if(!a.c)return norm(b.c,b.s,p);if(!b.c)return norm(a.c,a.s,p);const s=Math.min(a.s,b.s);return norm((a.c<<BigInt(a.s-s))+(b.c<<BigInt(b.s-s)),s,p);});}
function mul(...args){return args.map(ball).reduce((a,b)=>norm(a.c*b.c,a.s+b.s,Math.min(a.p+val(b),b.p+val(a))));}
function div(x,y){const a=ball(y);if(!a.c)throw Error("indeterminate denominator");return mul(x,norm(invOdd(a.c,a.p-a.s),-a.s,a.p-2*a.s));}
const sq=x=>mul(x,x),cube=x=>mul(x,x,x);
function curveChart(n,r,J,Z){
  const A=6n*BigInt(r)**2n-2n,N=24n*BigInt(n),j=ball(J),z=ball(Z),v=add(mul(3,sq(z)),-1),
    t=div(add(mul(-6,sq(j)),-A),v),q=add(mul(6,j),mul(3,z,sq(t))),h=mul(6,z,t),h2=mul(3,z),
    a=add(sq(h2),mul(-4,v)),b=add(mul(2,h,h2),mul(-12,t,v)),c=add(sq(h),mul(2,q,h2),mul(-12,sq(t),v)),
    d=add(mul(2,q,h),mul(-4,add(cube(t),2),v)),X=add(div(sq(d),mul(4,sq(q))),neg(c)),Y=div(add(mul(-1,d,X),mul(-2,sq(q),b)),mul(2,q));
  return {n,r,A,N,j,z,t,q,a,b,c,d,ae:6n*A,be:-2n*A**3n-27n*N**2n+4n,K:[div(add(X,div(c,3)),4),div(Y,8)]};
}
function ellipticAdd(E,P,Q,same=false){
  if(!P)return Q;if(!Q)return P;
  const [x,y]=P,[u,v]=Q,m=same?div(add(mul(3,sq(x)),E.ae),mul(2,y)):div(add(v,neg(y)),add(u,neg(x))),
    X=add(sq(m),neg(x),neg(u)),Y=add(mul(m,add(x,neg(X))),neg(y));
  return [X,Y];
}
function sourceAt(E,P,k){
 const {a,b,c,d,q,t,j,z,ae,be}=E,s=eps(2*k),u=eps(k);
 let shift,QU;
 if(!P){
   const B=add(4,mul(-1,div(c,3),s)),den=add(sq(B),mul(-4,sq(q),a,sq(s))),beta=add(mul(d,B),mul(2,sq(q),b,s)),alpha=mul(16,q);
   shift=div(add(mul(alpha,u),mul(beta,s)),den);
   const usquare=div(add(mul(sq(alpha),add(1,mul(ae,sq(s)),mul(be,cube(s)))),mul(2,alpha,beta,u),mul(sq(beta),s)),sq(den));
   QU=mul(B,usquare);
 }else{
   const [x,y]=P,den=add(1,mul(-1,x,s)),B=add(ae,mul(3,sq(x))),C=add(cube(x),mul(-1,ae,x),mul(-2,be));
   const px=div(add(x,mul(add(ae,sq(x)),s),mul(-2,y,u),mul(add(mul(ae,x),mul(2,be)),sq(s))),sq(den));
   const py=add(neg(y),div(add(mul(2,y,add(1,mul(ae,sq(s)),mul(be,cube(s)))),mul(-1,B,u),mul(C,s,u),mul(-2,sq(y),s,u),mul(B,y,sq(s)),mul(-1,C,y,cube(s))),cube(den)));
   const X=add(mul(4,px),neg(div(c,3))),W=mul(8,py);
   const b0=add(mul(d,X),mul(2,sq(q),b)),aa=add(sq(X),mul(-4,sq(q),a)),
     cc=add(sq(d),mul(-4,sq(q),c),mul(-4,sq(q),X)),pairs=[[add(b0,mul(2,q,W)),aa],[cc,add(b0,mul(-2,q,W))]];
   const candidates=[];
   for(const [U,V] of pairs){try{
      const T=add(mul(t,V),U),H=add(mul(X,sq(U)),mul(-1,d,U,V),mul(-2,sq(q),sq(V)),mul(-12,q,j,sq(V)),mul(-6,q,z,sq(T))),
       D=mul(4,q,add(mul(2,cube(V)),cube(T)));
      candidates.push([add(j,E.r,div(mul(H,V),D)),add(z,div(mul(H,T),D))]);
   }catch(e){if(e.message!=="indeterminate denominator")throw e;}}
   if(!candidates.length)throw Error("indeterminate denominator");
   return [0,1].map(i=>candidates.map(a=>a[i]).reduce((a,b)=>a.p>=b.p?a:b));

 }
 const tt=add(t,shift),Y=add(div(add(QU,mul(-1,d,shift)),mul(2,q)),neg(q)),
  h=div(add(Y,mul(-6,j),mul(-3,z,sq(tt))),mul(2,add(2,cube(tt))));
 return [add(j,h,E.r),add(z,mul(tt,h))];
}
function runCyclic(n,r,j,z,G=null,maxDepth=15) {
 const E=curveChart(n,r,j,z),cache=new Map([[0,null],[1,G?G.map(ball):E.K]]);
 function mult(m){if(cache.has(m))return cache.get(m);const h=Math.floor(m/2),Q=mult(h),double=ellipticAdd(E,Q,Q,true),V=m%2?ellipticAdd(E,double,cache.get(1)):double;cache.set(m,V);return V;}
 let period=1;
 while(period<=128){const Q=mult(period);if(Q[0].c && Q[1].c && val(Q[0])<=-2)break;period++;}
 if(period>128)throw Error("no formal subgroup step");
 const accepted=[],rejected=[],unknown=[];
 function walk(i,d,depth){
   const step=mult(d),k=-val(step[0])/2;if(!step[0].c||!step[1].c||k<1||!Number.isInteger(k)||val(step[1])!==-3*k)throw Error("bad formal valuation");
   let values=null;try{values=sourceAt(E,mult(i),k);}catch(e){if(e.message!=="indeterminate denominator")throw e;}
   if(values){
     const parity=values.map(v=>v.p<1?null:val(v)===0);
     if(parity.includes(false)){rejected.push([i,d]);return;}
     if(parity.every(v=>v===true)){accepted.push([i,d]);return;}
   }
   if(depth>=maxDepth){unknown.push([i,d]);return;}
   walk(i,d*2,depth+1);walk(i+d,d*2,depth+1);
 }
 for(let i=0;i<period;i++)walk(i,period,0);
 return {n,r,period,accepted,rejected,unknown};
}
export {ball,val,curveChart,ellipticAdd,sourceAt,runCyclic};
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
const fixtures=[
 [4,4,-107,135],[8,1,-4,7],[8782,84,12,-67],
 [8782,102,[-534n,5n],[1052n,5n]],[8782,154,[-1721n,11n],[3423n,11n]],[8782,1274,1024,-2297]
];
for(const args of fixtures){
  const answer=runCyclic(...args);
  if(answer.unknown.length)throw Error("unresolved discs");
  const full=Math.max(...[...answer.accepted,...answer.rejected].map(x=>x[1]));
  for(let i=0;i<full;i++){
    const count=[...answer.accepted,...answer.rejected].filter(([a,m])=>i%m===a).length;
    if(count!==1)throw Error("partition gap or overlap");
    const valid=answer.accepted.some(([a,m])=>i%m===a);
    const expected=args[0]===8 || ((args[0]===4||args[1]===154)&&i%2===0);
    if(valid!==expected)throw Error("unexpected parity pattern");
  }
  console.log(JSON.stringify(answer));
}
}
