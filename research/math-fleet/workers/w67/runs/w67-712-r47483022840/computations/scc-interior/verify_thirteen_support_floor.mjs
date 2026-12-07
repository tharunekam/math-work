const Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("denominator");let a=n<0n?-n:n,b=d;while(b){const c=a%b;a=b;b=c;}return[n/a,d/a];};
const add=(x,y)=>Q(x[0]*y[1]+x[1]*y[0],x[1]*y[1]),sub=(x,y)=>Q(x[0]*y[1]-x[1]*y[0],x[1]*y[1]),mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),cmp=(x,y)=>x[0]*y[1]<x[1]*y[0]?-1:x[0]*y[1]>x[1]*y[0]?1:0,sq=x=>mul(x,x),max=(a,b)=>cmp(a,b)>=0?a:b,show=x=>x[0]+"/"+x[1];
const one=Q(1),two=Q(2),six=Q(6),eight=Q(8);
function sideRange(n,X,a,c){let hi=Q(0);const cases=[];for(let k=0;k<=n;k++){const t=n-k,h=k?Q(3*k+1,4):Q(0);if(t===0){if(cmp(X,h)<=0)cases.push([k,"0/1"]);continue;}
 const u=max(div(mul(Q(t),a),mul(two,c)),sub(X,h));if(cmp(u,div(mul(Q(t),a),c))>0)continue;
 const f=sub(mul(a,u),div(mul(c,sq(u)),Q(t)));hi=max(hi,f);cases.push([k,show(f)]);}return {hi,cases};}
function priced(n,m,pa,pb){const a=Q(pa,10),b=Q(pb,10),A=sideRange(n,Q(27,10),a,sub(eight,b)),B=sideRange(m,one,b,sub(eight,a)),H=sub(sub(div(add(a,b),two),div(sq(a),mul(six,sub(six,b)))),div(sq(b),mul(six,sub(six,a)))),score=sub(H,div(add(A.hi,B.hi),two));if(cmp(score,one)<=0)throw Error("nonpositive score margin");return{largeSize:n,otherSize:m,price:[show(a),show(b)],largeCost:show(A.hi),otherCost:show(B.hi),score:show(score),largeFaces:A.cases,otherFaces:B.cases};}
export function replay(){const fives=[],a=Q(59,20),H=sub(div(a,two),div(sq(a),Q(36))),cut=Q(13,32);
 if(cmp(sub(Q(8,3),mul(Q(3),cut)),add(one,div(a,eight)))<=0)throw Error("largest weights");
 for(let h=0;h<=3;h++){const t=3-h,w=sub(Q(11,12),mul(Q(h),cut));let P;if(h<=1){if(cmp(w,div(mul(Q(t),a),Q(16)))<0)throw Error("wrong concavity branch");P=sub(mul(a,w),div(mul(eight,sq(w)),Q(t)));}else P=div(mul(Q(t),sq(a)),Q(32));const score=sub(H,div(P,two));if(cmp(score,one)<=0)throw Error("small third");fives.push(show(score));}
 const c=Q(13,4),score=sub(sub(div(c,two),div(sq(c),Q(36))),div(sq(c),Q(32)));if(cmp(score,one)<=0)throw Error("large third");
 return {fiveVertexMass:"8/3",smallThird:fives,largeThird:show(score),higher:[priced(6,6,21,13),priced(7,5,16,17),priced(6,7,22,11)]};}
if(import.meta.url===new URL("file:"+process.argv[1]).href)console.log(JSON.stringify(replay()));