import {readFileSync} from "node:fs";

function verifyOneStrictlyInactive(code) {
 function rat(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw new Error("Nonpositive denominator");
  let a=n<0n?-n:n,b=d;while(b){const t=a%b;a=b;b=t;}return [n/a,d/a];}
 const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],
  sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),
  cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,
  min=(...x)=>x.reduce((a,b)=>cmp(a,b)<0?a:b),max=(...x)=>x.reduce((a,b)=>cmp(a,b)>0?a:b);
 const zero=rat(0),one=rat(1),half=rat(1,2),third=rat(1,3),two=rat(2),three=rat(3),six=rat(6);
 const square=a=>mul(a,a),complement=a=>sub(one,a),parabola=a=>mul(a,complement(a));
 function leafLowerBound(b){
  const [[a,A],[k,K],[w,W],[u,U]]=b;
  const maxw=cmp(w,half)<=0&&cmp(half,W)<=0?rat(1,4):max(parabola(w),parabola(W));
  const minU=min(parabola(u),parabola(U));
  const lhsBase=add(sub(div(add(one,k),two),div(one,mul(six,a))),mul(mul(w,div(square(sub(a,one)),a)),minU));
  if(cmp(lhsBase,zero)<0)throw new Error("Loss of monotonicity before squaring");
  const e=mul(sub(A,one),complement(u)),h=max(zero,sub(A,rat(3,2)));
  const cap=min(one,mul(three,mul(W,K)),mul(six,mul(maxw,mul(sub(A,one),U))));
  const xMax=sub(mul(two,K),rat(2,3)),kink=mul(rat(2,3),sub(one,cap));
  const xTest=[zero,xMax,min(xMax,max(zero,kink))];
  const best=max(...xTest.map(x=>add(mul(h,x),mul(e,min(cap,sub(one,mul(rat(3,2),x)))))));
  return sub(mul(rat(4),square(lhsBase)),add(sub(one,mul(half,square(k))),best));
 }
 let at=0,leaves=0,nodes=0,depth=0,minGap=null;
 function visit(b,d){
  if(at>=code.length)throw new Error("Truncated subdivision");const token=code[at++];nodes++;depth=Math.max(depth,d);
  if(token==="."){const g=leafLowerBound(b);if(cmp(g,zero)<=0)throw new Error("Failed rational leaf "+leaves);
   leaves++;minGap=minGap===null?g:min(minGap,g);return;}
  if(!["0","1","2","3"].includes(token))throw new Error("Invalid split");const j=Number(token),mid=div(add(b[j][0],b[j][1]),two);
  const left=b.map(p=>p.slice()),right=b.map(p=>p.slice());left[j][1]=mid;right[j][0]=mid;visit(left,d+1);visit(right,d+1);
 }
 visit([[one,three],[third,rat(2,3)],[zero,one],[zero,one]],0);
 if(at!==code.length||nodes!==2*leaves-1||leaves!==1949)throw new Error("Incomplete subdivision");
 return {status:"EXACT_ONE_STRICTLY_INACTIVE_EXCLUDED_FOR_OPPOSITE_MASS_AT_MOST_THREE",
  rational_verifier:"reduced signed BigInt fractions, exact endpoint-and-breakpoint maximization",nodes,leaves,depth,
  minimum_strict_rational_gap:{numerator:String(minGap[0]),denominator:String(minGap[1])}};
}

const code=readFileSync(new URL("./one-excess-splits.txt",import.meta.url),"utf8").trim();
console.log(JSON.stringify(verifyOneStrictlyInactive(code),null,2));
