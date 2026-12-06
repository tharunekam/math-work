"use strict";
// Exact rational checks for the uniform whole permutations in a displacement window.
function gcd(a,b){a=a<0n?-a:a;while(b){const c=a%b;a=b;b=c;}return a<0n?-a:a;}
function frac(x,y=1n){x=BigInt(x);y=BigInt(y);if(!y)throw Error("zero denominator");
 if(y<0n){x=-x;y=-y;}const d=gcd(x,y);return {x:x/d,y:y/d};}
function q(a){return typeof a==="object"?a:frac(a);}
function plus(...args){return args.map(q).reduce((a,b)=>frac(a.x*b.y+b.x*a.y,a.y*b.y),frac(0));}
function times(...args){return args.map(q).reduce((a,b)=>frac(a.x*b.x,a.y*b.y),frac(1));}
function neg(a){a=q(a);return frac(-a.x,a.y);}
function sub(a,b){return plus(a,neg(b));}
function div(a,b){b=q(b);return times(a,frac(b.y,b.x));}
function sq(a){return times(a,a);}
function le(a,b){return sub(a,b).x<=0n;}
function assert(test,label){if(!test)throw Error(label);}




const N=1150, cuts=400, lo=frac(43,40), m=frac(64,25), k=frac(19,50), b0=frac(89,50), v=frac(207,50);
const T=div(2*N,times(N-1,lo)),V=sub(times(plus(m,lo),T),times(m,lo)),H=plus(sq(m),times(m,v));
const w=N-65-10,I=div(times(w,sub(sq(w),1)),24*N*N);
assert(le(times(div(m,lo),plus(1,div(N,I))),100),"deep insertion");
function up(x,gran=10n**11n){return frac((x.x*gran+x.y-1n)/x.y,gran);}
function min(a,b){return le(a,b)?a:b;}
function display(x){const f=up(x,10n**9n);return Number(f.x)/Number(f.y);}
const counts=[0,0,0];let maximum=frac(0),winner=null;
for(let block=0;block<cuts;block++){
 const a=frac(block,cuts),b=frac(block+1,cuts);
 const h=times(2,sq(m),b),M=plus(b0,times(sq(m),b)),W=plus(times(2,m,T),times(8,sq(m),b));
 const G={65:frac(100)};
 for(let r=64;r>=1;r--){
  const deleted=min(times(r,M),plus(times(r,b0),times(4,sq(m),b)));
  const den=sub(sub(N,h),deleted),A=div(plus(times(2,h),deleted),den),
    B=div(plus(times(N,sub(1,k)),h,times(8,sq(m),b),deleted),den);
  G[r]=up(plus(1,A,times(B,sub(G[r+1],1))));
 }
 const pair=times(sub(sq(G[1]),1),m,sub(m,lo));
 const err=plus(pair,times(div(sq(G[1]),sub(1,div(plus(h,M),N))),
     plus(div(times(plus(G[2],1),plus(times(plus(H,times(2,sq(m))),V),times(16,sq(sq(m)),b))),2*N),
          div(times(sub(G[2],1),V,W),2))));
 const options=[err];
 if(block){
  const V2=min(V,times(sub(1,a),sq(m)));
  options.push(div(times(sub(sq(G[1]),1),V2),a),
    plus(pair,div(times(G[1],sub(G[1],1),V2),a)));
 }
 let choice=0;
 for(let j=1;j<options.length;j++)if(le(options[j],options[choice]))choice=j;
 if(le(maximum,options[choice])){maximum=options[choice];winner=block;}
 counts[choice]++;
 assert(le(options[choice],frac(114,100)),"strict derivative block "+block);
}
console.log(JSON.stringify({minimumOrder:N,displacementRatioCells:cuts,certificationMethodCellCounts:counts,
  worst: {index:winner,left:winner+"/"+cuts,right:(winner+1)+"/"+cuts,errorUpper:display(maximum)},baseline:"1849/1600",
  conclusion:"All isolated band transpositions of arbitrary span have strictly positive derivative from the natural endpoint"},null,2));
