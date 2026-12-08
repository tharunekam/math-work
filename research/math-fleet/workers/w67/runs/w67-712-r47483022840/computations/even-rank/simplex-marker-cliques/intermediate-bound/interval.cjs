'use strict';
// Exact rational interval certificate for the asymptotic rank-eight counting inequalities.
function rational(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error('zero denominator');if(d<0){n=-n;d=-d;}let a=n<0?-n:n,b=d;while(b)[a,b]=[b,a%b];return [n/a,d/a];}
const cmp=(a,b)=>a[0]*b[1]>b[0]*a[1]?1:a[0]*b[1]<b[0]*a[1]?-1:0;
const add=(a,b)=>rational(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],mul=(a,b)=>rational(a[0]*b[0],a[1]*b[1]),inv=a=>rational(a[1],a[0]);
const num=(n,d)=>[rational(n,d),rational(n,d)],plus=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],minus=(a,b)=>plus(a,[neg(b[1]),neg(b[0])]);
function times(a,b){const v=[mul(a[0],b[0]),mul(a[0],b[1]),mul(a[1],b[0]),mul(a[1],b[1])].sort(cmp);return [v[0],v[3]];}
function div(a,b){if(b[0][0]<=0)throw Error('nonpositive divisor');return times(a,[inv(b[1]),inv(b[0])]);}
const sq=a=>times(a,a);
function values(p){
 const one=num(1),u=num(9),r=num(8),q=minus(one,p),e=minus(r,times(u,p)),j=plus(one,div(sq(e),times(num(81),times(p,q)))),
       c=minus(one,div(num(44,45),j)),z=div(plus(e,c),u),w=div(minus(times(r,c),e),u);
 const eta=num(864,55),base=num(16,55),K=num(29,5),
       R=plus(base,times(eta,plus(div(sq(z),q),div(sq(w),p)))),
       L=minus(K,times(times(num(2),eta),plus(div(times(num(2),z),times(u,q)),div(times(num(7),w),times(u,p))))),
       upper=minus(plus(num(16),times(num(45),p)),times(num(72),sq(p)));
 if(L[0][0]<=0||w[0][0]<=0||z[0][0]<=0)return {indeterminate:true};
 const required=div(plus(times(times(L,num(16)),c),times(num(7),R)),plus(L,num(7)));
 return {gap:minus(upper,required),L,z,w};
}
function proof(){
 const denominator=10n**12n,low=rational(873714896682n,denominator),high=rational(873714896683n,denominator),top=rational(7,8);
 if(values([low,low]).gap[0][0]<=0||values([high,high]).gap[1][0]>=0)throw Error('root signs');
 let leaves=0,maxDepth=0;
 function enclose(a,b,depth){
   const r=values([a,b]);if(!r.indeterminate&&r.gap[1][0]<0){leaves++;if(depth>maxDepth)maxDepth=depth;return;}
   if(depth>=65)throw Error('failed upper enclosure');const m=mul(add(a,b),rational(1,2));enclose(a,m,depth+1);enclose(m,b,depth+1);
 }
 enclose(high,top,0);return {lowerRootTest:'873714896682/1000000000000',upperBound:'873714896683/1000000000000',verifiedOn:'[873714896683/1000000000000,7/8]',negativeIntervalLeaves:leaves,maxDepth};
}
module.exports={proof,values};
