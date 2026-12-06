'use strict';
function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a<0n?-a:a;}
function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const sub=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const scale=(a,n,d=1)=>mul(a,Q(n,d));
const sq=a=>mul(a,a);
function logBounds(x){
 const y=div(sub(x,Q(1)),add(x,Q(1))),z=sq(y);let t=y,sum=Q(0);
 if(y[0]<0n||y[0]>=y[1])throw Error('log series interval');
 for(let i=0;i<18;i++){sum=add(sum,scale(t,2,2*i+1));t=mul(t,z);}
 const err=div(scale(t,2,37),sub(Q(1),z));return [sum,add(sum,err)];
}
function enclose(x,lower){const n=10n**15n;if(x[0]<0n)throw Error('negative output');
 return String((x[0]*n+(lower?0n:x[1]-1n))/x[1]);}
function run(){
 const a=Q(30,43),c=Q(15,28),k=Q(40,59),g=Q(9,100),l=logBounds(div(a,c)),m=logBounds(div(a,k)),one=Q(1);
 const G=x=>add(add(mul(a,sub(one,a)),sub(sq(a),sq(c))),sub(scale(x,1,4),scale(sub(a,c),3,2)));
 const R=x=>sub(add(scale(sub(one,sq(a)),1,2),scale(sub(sq(a),sq(c)),1,4)),scale(x,1,8));
 const DG=x=>mul(g,sub(scale(sub(a,k),1,2),scale(x,1,4)));
 const DR=x=>mul(g,add(scale(sub(sq(a),sq(k)),1,4),scale(x,1,8)));
 const lo=div(add(G(l[0]),DG(m[1])),sub(sub(one,R(l[1])),DR(m[0])));
 const hi=div(add(G(l[1]),DG(m[0])),sub(sub(one,R(l[0])),DR(m[1])));
 const baseLo=div(G(l[0]),sub(one,R(l[1]))),baseHi=div(G(l[1]),sub(one,R(l[0])));
 const cap=add(R(l[0]),mul(g,scale(sub(sq(a),sq(k)),1,2)));
 if(cap[0]*100n>=28n*cap[1]||sub(lo,baseHi)[0]<=0n)throw Error('gain or contraction');
 const j=Q(20,39),eta=Q(1,200),b=Q(1,2);
 const panels=[
   [Q(5,9),Q(4,7),Q(99,200),Q(1,5),Q(49,50)],
   [Q(4,7),Q(3,5),Q(17,35),Q(1,4),Q(19,20)],
   [Q(3,5),Q(5,8),Q(47,100),Q(1,3),Q(9,10)],
   [Q(5,8),Q(2,3),Q(20,43),Q(2,5),Q(43,50)],
   [Q(2,3),k,mul(a,k),Q(1,2),Q(3,4)]
 ];
 let gLo=Q(0),gHi=Q(0),rLo=Q(0),rHi=Q(0),massLo=Q(0),massHi=Q(0);
 function atLeast(x,y){if(sub(x,y)[0]<0n)throw Error('endpoint bound');}
 for(const [A,B,lower,theta,mu] of panels){
   atLeast(sub(Q(2),div(one,A)),theta);
   atLeast(scale(lower,2),sub(one,mul(A,sub(one,mu))));
   atLeast(lower,mul(a,B));atLeast(b,lower);atLeast(k,B);
   const exact=theta[0]*273n<=theta[1]*121n?scale(sub(Q(11),scale(theta,6)),1,10):scale(sub(one,theta),3,2);
   if(sub(exact,mu)[0]!==0n)throw Error('exception exponent');
   const logs=logBounds(div(B,A)),width=sub(b,lower),slope=mul(width,sub(add(b,lower),one)),constant=mul(width,sub(B,A));
   gLo=add(gLo,add(constant,mul(slope,logs[1])));
   gHi=add(gHi,add(constant,mul(slope,logs[0])));
   let rr=scale(sub(sq(b),sq(lower)),1,2);rLo=add(rLo,mul(rr,logs[0]));rHi=add(rHi,mul(rr,logs[1]));
   massLo=add(massLo,mul(width,logs[0]));massHi=add(massHi,mul(width,logs[1]));
 }
 const jl=logBounds(div(c,j));
 const jg=x=>mul(eta,add(sub(sub(sq(c),sq(j)),scale(sub(c,j),3,2)),scale(x,1,4)));
 const jr=x=>mul(eta,sub(scale(sub(sq(c),sq(j)),1,4),scale(x,1,8)));
 const jl0=add(gLo,jg(jl[0])),jl1=add(gHi,jg(jl[1])),rr0=add(rLo,jr(jl[1])),rr1=add(rHi,jr(jl[0]));
 const L=div(add(add(G(l[0]),DG(m[1])),jl0),sub(sub(sub(one,R(l[1])),DR(m[0])),rr0));
 const U=div(add(add(G(l[1]),DG(m[0])),jl1),sub(sub(sub(one,R(l[0])),DR(m[1])),rr1));
 const capExt=add(cap,rr1);atLeast(Q(3,10),capExt);atLeast(L,hi);
 return {unit:'1000000000000000',previous:[enclose(lo,true),enclose(hi,false)],extended:[enclose(L,true),enclose(U,false)],extraExactPairProbability:[enclose(massLo,true),enclose(massHi,false)],additionalGain:[enclose(jl0,true),enclose(jl1,false)],additionalRestart:[enclose(rr0,true),enclose(rr1,false)],contractionUpper:enclose(capExt,false),panels:panels.map(row=>row.map(v=>v.join('/'))),jiaOrderWeight:'1/200',originalLeanVerdict:null};

}
module.exports={run,rational:{Q,add,sub,mul,div,scale,sq,logBounds,enclose}};if(require.main===module)console.log(JSON.stringify(run(),null,2));
