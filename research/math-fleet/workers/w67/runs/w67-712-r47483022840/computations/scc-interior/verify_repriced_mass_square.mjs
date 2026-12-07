function verifyMassSquare(domain,code) {
 function rat(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw new Error("Nonpositive denominator");
  let a=n<0n?-n:n,b=d;while(b){const t=a%b;a=b;b=t;}return [n/a,d/a];}
 const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],
  sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),
  cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,
  min=(...x)=>x.reduce((a,b)=>cmp(a,b)<0?a:b),max=(...x)=>x.reduce((a,b)=>cmp(a,b)>0?a:b);
 const zero=rat(0),one=rat(1),half=rat(1,2),third=rat(1,3),two=rat(2),three=rat(3),six=rat(6);
 const square=a=>mul(a,a),complement=a=>sub(one,a),parabola=a=>mul(a,complement(a));
 const four=rat(4),seven=rat(7),nine=rat(9),eta=rat(5,3);
 const midway=(a,b)=>div(add(a,b),two);
 let empty=0,leaves=0,nodes=0,depth=0,cursor=0,gap=null;
 function upperBound(box){
  const [[a,A],[b,bUpper],[z,Z]]=box,B=min(bUpper,A);
  if(cmp(b,A)>0){return null;}
  const u=sub(mul(sub(a,one),sub(b,one)),one);
  const U=sub(mul(sub(A,one),sub(B,one)),one),t=max(zero,add(u,z)),T=add(U,Z);
  if(cmp(T,zero)<0){return null;}
  const u2=cmp(u,zero)>0?square(u):cmp(U,zero)<0?square(U):zero;
  const la=add(sub(one,Z),div(mul(sub(a,one),Z),mul(three,a)));
  const h=mul(rat(1152,625),mul(sub(A,one),add(div(one,mul(two,b)),div(A,mul(rat(8),la)))));
  const c=div(add(rat(16),mul(nine,A)),rat(25));
  const K=sub(add(two,div(t,A)),mul(Z,add(one,div(sub(div(one,b),div(one,A)),three))));
  if(cmp(K,zero)<0)throw new Error("Nonpositive lower bound before squaring");
  const Kupper=add(sub(two,z),div(T,a)), slope=add(add(h,div(sub(neg(mul(two,a)),rat(48)),rat(25))),div(mul(two,Kupper),b));
  const curv=add(h,div(z,square(B)));
  const vertex=max(zero,min(rat(2,3),div(slope,mul(two,curv))));
  const variance=mul(vertex,sub(slope,mul(curv,vertex)));
  const positive=add(add(mul(two,mul(Z,c)),mul(B,mul(sub(A,one),T))),add(mul(rat(5,18),square(Z)),mul(Z,variance)));
  const negative=add(square(K),add(mul(half,u2),mul(rat(5,12),square(t))));
  return sub(positive,negative);
 }
 let path="";
 function split(box,i){const m=midway(...box[i]),l=box.map(x=>x.slice()),r=box.map(x=>x.slice());l[i][1]=m;r[i][0]=m;return [l,r];}
 function visit(box,d){
  if(d>65)throw Error("unresolved depth limit "+d);
  nodes++;depth=Math.max(depth,d);const g=upperBound(box);
  if(cursor>=code.length)throw Error("missing token");
  const tok=code[cursor++];
  if(tok==="."){if(g!==null&&cmp(g,zero)>=0)throw Error("unproved leaf");leaves++;
    if(g===null)empty++;else gap=gap===null?neg(g):min(gap,neg(g));path+=".";return;}
  if(!["0","1","2"].includes(tok))throw Error("invalid split");path+=tok;
  for(const b of split(box,Number(tok)))visit(b,d+1);
 }
 const Amax=rat(...domain[0]),Bmax=rat(...domain[1]);
 visit([[two,Amax],[rat(7,5),Bmax],[zero,half]],0);
 if(cursor!==code.length||nodes!==2*leaves-1)throw Error("incomplete subdivision");
 return {status:"EXACT_MASS_SQUARE_EXCLUSION",largest_part_cap:domain[0].join("/"),other_part_cap:domain[1].join("/"),method:"reduced signed BigInt rational interval bounds; exact maximization of concave quadratic in D/Z",nodes,leaves,empty,depth,minimum_rational_gap:{numerator:String(gap[0]),denominator:String(gap[1])}};
}


const certificates=[{"domain":[[20,9],[20,9]],"tree":"21..12.12.1.2.0..12.0.1.2..2.01..12.0..2.0.1..121..120..01.0..12.0.1.2..02..2.10..0.2..02.0.1..21..102.1..2.10.2..0.2.1..02.0.1..21..102..2.1.0..02..2.10..0..20.1.2..012.0.12..2...120.1..012.0.1..2.01..12..2..120..012.0..2.0..12.01..1.2..2.01..12..2.0..20.1..012.0.1..2.0.1..120..01.2..12.0..2.0.1..20..012..2.0..12.0.1..2.01..1.2..20.12..0..012.0.12..2.0...1201..1.2..012.0.1..2.01..12..2..120.1..012.0..2.0..12.01..12..2..20..01..12.0..2.0..20.1..012.0.1..2.0.1..120..012..2..12.0.1..2.0.1..20.1..012..2.0..12.0.1..2.01..1.2..012.012...2.12.0..0...212..0..1201..1.2..012.01..1..2.01..12..2..120.1..012.0..2.0..12.01..12..2..20..01..12.0..2.0..20.1..012.0.1..2.0.1..120..01.2..12.0..2.0.1..20..012..2..12.0.1..2.0.1..012.012...2.12.0..0...212..0..1201..1.2..012.0.1..2.01..1.2..120.1..012.0..2.0..12.01..1.2..20..01..12..2..20.1..012.0..2.0.1..120..01..12.0..2.0..20..01.2..12.0..2.0.1..012.0.2.12..0...212..0..1201..1..012.0.1..2.0.1..120..012..2..12.0.1..2.0.1..20.1..012.0..2.0..12.01..1..2.01..12..2..012.0.2.1...212..0..120.1..012.0..2.0.1..120..01..12..2.0..20..01..12.0..2.0..012.0.2.1...21..120..012..2..12.0.1..2.0.1..012.0...21..12.0.1..0.2.1.."},{"domain":[[56,25],[21,10]],"tree":"2.12.12.1.2..2.10.2.1..0.2.10..0..21.0.1..120.1..012..0.2..121..10.1..0.0.1..02.1.0..12.01..12..2..2.01..12.0..2.0..021..10.2.1..0.2.1.0..120.1..012.0.1..2.0.1..12.012..2..12.0.1..2.0.1..20..012.0..2.0..12.01..12..2..2.01..12.0..2.0..20.1..012.0.1.2..2.01..12..2.0..120.1..012.0.1..2.0.1..120..01.2..12.0.1..2.0.1..20..012..2.0..12.0.1.2..2.01..12..2..20.1..012.0.1..2.01..12..2..120.1..012.0..2.0..12.01..12.0..2.0..20..01.2..12.0..2.0.1..20.1..012.0.1..2.0.1..120..012..2..12.0.1..2.0.1.2..20.1..012.0..2.0..12.01..12..2..20..01..12.0..2.0.."}];
console.log(JSON.stringify(certificates.map(x=>verifyMassSquare(x.domain,x.tree)),null,2));
