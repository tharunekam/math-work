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
 return {unit:'1000000000000000',previous:[enclose(baseLo,true),enclose(baseHi,false)],
  threeTransitionBound:[enclose(lo,true),enclose(hi,false)],certifiedImprovementAtLeast:enclose(sub(lo,baseHi),true),contractionUpper:enclose(cap,false),originalLeanVerdict:null};
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(),null,2));
