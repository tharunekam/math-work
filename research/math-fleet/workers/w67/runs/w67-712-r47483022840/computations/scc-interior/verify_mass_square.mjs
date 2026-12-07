import { readFileSync } from "node:fs";

function verifyMassSquare(code) {
 function rat(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw new Error("Nonpositive denominator");
  let a=n<0n?-n:n,b=d;while(b){const t=a%b;a=b;b=t;}return [n/a,d/a];}
 const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],
  sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),
  cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,
  min=(...x)=>x.reduce((a,b)=>cmp(a,b)<0?a:b),max=(...x)=>x.reduce((a,b)=>cmp(a,b)>0?a:b);
 const zero=rat(0),one=rat(1),half=rat(1,2),third=rat(1,3),two=rat(2),three=rat(3),six=rat(6);
 const square=a=>mul(a,a),complement=a=>sub(one,a),parabola=a=>mul(a,complement(a));
 const four=rat(4),seven=rat(7),nine=rat(9),eta=rat(13,10);
 const midway=(a,b)=>div(add(a,b),two);
 let empty=0,leaves=0,nodes=0,depth=0,cursor=0,gap=null;
 function upperBound(box){
  const [[a,A],[b,bUpper],[z,Z]]=box,B=min(bUpper,A);
  if(cmp(b,A)>0){empty++;return null;}
  const u=sub(mul(sub(a,one),sub(b,one)),one);
  const U=sub(mul(sub(A,one),sub(B,one)),one),t=max(zero,add(u,z)),T=add(U,Z);
  if(cmp(T,zero)<0){empty++;return null;}
  const u2=cmp(u,zero)>0?square(u):cmp(U,zero)<0?square(U):zero;
  const la=add(sub(one,Z),div(mul(sub(a,one),Z),mul(three,a)));
  const h=mul(rat(81,32),mul(sub(A,one),add(div(one,mul(two,b)),div(A,mul(rat(8),la)))));
  const c=div(add(three,A),four);
  const K=sub(add(two,div(t,A)),mul(Z,add(one,div(sub(div(one,b),div(one,A)),three))));
  if(cmp(K,zero)<0)throw new Error("Nonpositive lower bound before squaring");
  const Kupper=add(sub(two,z),div(T,a)), slope=add(add(h,div(sub(A,nine),four)),div(mul(two,Kupper),b));
  const curv=add(h,div(z,square(B)));
  const vertex=max(zero,min(rat(2,3),div(slope,mul(two,curv))));
  const variance=mul(vertex,sub(slope,mul(curv,vertex)));
  const positive=add(add(mul(two,mul(Z,c)),mul(B,mul(sub(A,one),T))),add(mul(rat(13,126),square(Z)),mul(Z,variance)));
  const negative=add(square(K),add(mul(half,u2),mul(rat(13,40),square(t))));
  return sub(positive,negative);
 }
 function visit(box,d){
  if(cursor>=code.length)throw new Error("Missing branch token");
  const tok=code[cursor++];nodes++;depth=Math.max(depth,d);
  if(tok==="."){
   leaves++;const g=upperBound(box);if(g===null)return;
   if(cmp(g,zero)>=0)throw new Error("Nonnegative rational upper bound at leaf "+leaves);
   gap=gap===null?neg(g):min(gap,neg(g));return;
  }
  if(!["0","1","2"].includes(tok))throw new Error("Invalid branch token");
  const i=Number(tok),[[a,A],[b,B],[z,Z]]=box,mid=midway(...box[i]);
  const left=box.map(pair=>pair.slice()),right=box.map(pair=>pair.slice());
  left[i][1]=mid;right[i][0]=mid;visit(left,d+1);visit(right,d+1);
 }
 visit([[two,rat(11,5)],[rat(7,5),rat(11,5)],[zero,half]],0);
 if(cursor!==code.length||nodes!==2*leaves-1||leaves!==268)throw new Error("Incomplete tree");
 return {status:"EXACT_MASS_SQUARE_EXCLUSION",maximum_part_mass:"11/5",method:"reduced signed BigInt rational interval bounds; exact maximization of concave quadratic in D/Z",nodes,leaves,empty,depth,minimum_rational_gap:{numerator:String(gap[0]),denominator:String(gap[1])}};
}

const tree = readFileSync(new URL("./mass-square-tree.txt", import.meta.url), "utf8").trim();
console.log(JSON.stringify(verifyMassSquare(tree),null,2));
