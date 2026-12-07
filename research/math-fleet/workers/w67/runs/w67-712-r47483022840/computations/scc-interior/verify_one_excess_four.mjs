import {readFileSync} from "node:fs";

function verifyOneOverflowMassFour(ranges) {
 function rat(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw new Error("Nonpositive denominator");
  let a=n<0n?-n:n,b=d;while(b){const t=a%b;a=b;b=t;}return [n/a,d/a];}
 const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],
  sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),
  cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,
  min=(...x)=>x.reduce((a,b)=>cmp(a,b)<0?a:b),max=(...x)=>x.reduce((a,b)=>cmp(a,b)>0?a:b);
 const zero=rat(0),one=rat(1),half=rat(1,2),third=rat(1,3),two=rat(2),three=rat(3),six=rat(6);
 const square=a=>mul(a,a),complement=a=>sub(one,a),parabola=a=>mul(a,complement(a));
 const four=rat(4),eight=rat(8),fixed=[[0,40],[40,45],[45,48],[48,49],[49,50]];
 const summary=[];let globalGap=null,totalLeaves=0,totalNodes=0;
 if(ranges.length!==fixed.length)throw new Error("Missing Z ranges");
 for(let zIndex=0;zIndex<ranges.length;zIndex++){
  const {lowPct,highPct,preorder}=ranges[zIndex];if(lowPct!==fixed[zIndex][0]||highPct!==fixed[zIndex][1])throw new Error("Mispartitioned Z");
  const l=rat(lowPct,100),z=rat(highPct,100);
  let at=0,nodes=0,leaves=0,empty=0,minGap=null,depth=0;
  function leaf(b){
   const [[a,A],[k,K],[w,W],[u,U]]=b,slo=mul(sub(a,one),u);
   const y=div(mul(mul(l,square(complement(K))),sub(a,one)),sub(sub(a,l),mul(w,slo)));
   const yhi=sub(rat(4,3),mul(two,k));if(cmp(y,yhi)>0){empty++;return null;}
   const pmin=(a,b)=>min(parabola(a),parabola(b)),pmax=(a,b)=>cmp(a,half)<=0&&cmp(half,b)<=0?rat(1,4):max(parabola(a),parabola(b));
   const rate=(v,k)=>div(sub(add(one,mul(sub(v,two),k)),y),v);
   const coef=v=>div(square(sub(v,one)),v);
   const lower=add(add(complement(z),mul(z,min(rate(a,k),rate(A,k)))),mul(mul(w,coef(a)),pmin(u,U)));
   const upper=add(add(complement(z),mul(z,max(rate(a,K),rate(A,K)))),mul(mul(W,coef(A)),pmax(u,U)));
   const correction=mul(max(zero,sub(div(mul(eight,upper),a),three)),sub(yhi,y));
   const e=mul(sub(A,one),complement(u)),h=sub(mul(two,A),three),R=sub(two,mul(three,y));
   const cap=min(R,mul(six,mul(W,K)),div(mul(six,mul(pmax(w,W),mul(sub(A,one),U))),z));
   const xMax=min(sub(mul(two,K),rat(2,3)),div(R,three));
   if(cmp(lower,zero)<=0||cmp(xMax,zero)<0)throw new Error("Invalid elementary bounds");
   const kink=div(sub(R,cap),three);
   const envelope=max(...[zero,xMax,min(xMax,max(zero,kink))].map(x=>add(mul(h,x),mul(e,min(cap,sub(R,mul(three,x)))))));
   const right=add(add(sub(sub(two,mul(three,y)),mul(two,mul(square(k),z))),envelope),correction);
   return sub(div(mul(four,square(lower)),z),right);
  }
  function visit(b,d){
   if(at>=preorder.length)throw new Error("Partial tree");const token=preorder[at++];nodes++;depth=Math.max(depth,d);
   if(token==="."){const g=leaf(b);leaves++;if(g===null)return;if(cmp(g,zero)<=0)throw new Error("Nonpositive exact box "+zIndex+"/"+leaves);
    minGap=minGap===null?g:min(minGap,g);return;}
   if(!["0","1","2","3"].includes(token))throw new Error("Invalid split");const j=Number(token),mid=div(add(...b[j]),two);
   const lo=b.map(p=>p.slice()),hi=b.map(p=>p.slice());lo[j][1]=mid;hi[j][0]=mid;visit(lo,d+1);visit(hi,d+1);
  }
  visit([[three,four],[third,rat(2,3)],[zero,one],[zero,one]],0);
  if(at!==preorder.length||nodes!==2*leaves-1)throw new Error("Incomplete box partition");
  totalNodes+=nodes;totalLeaves+=leaves;globalGap=globalGap===null?minGap:min(globalGap,minGap);
  summary.push({lowPct,highPct,nodes,leaves,empty,depth,minimum_gap:minGap.map(String)});
 }
 if(totalLeaves!==32637)throw new Error("Incorrect leaf count");
 return {status:"EXACT_ONE_STRICTLY_INACTIVE_EXCLUDED_FOR_OPPOSITE_MASS_AT_MOST_FOUR",new_A_interval:[3,4],
  previous_A_le_three_proof_tree:"8e8b6b13d3fcf6633058a18bfb03b76bc50ef369",nodes:totalNodes,leaves:totalLeaves,
  minimum_strict_rational_gap:globalGap.map(String),ranges:summary};
}

const ranges=JSON.parse(readFileSync(new URL("./one-excess-four-splits.json",import.meta.url),"utf8"));
console.log(JSON.stringify(verifyOneOverflowMassFour(ranges),null,2));
