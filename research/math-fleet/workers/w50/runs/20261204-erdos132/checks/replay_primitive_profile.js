// Exact arithmetic in Q(theta), theta^3=2. Integer representatives only.
const zero=[0n,0n,0n], one=[1n,0n,0n], theta=[0n,1n,0n];
const add=(a,b)=>a.map((v,i)=>v+b[i]);
const neg=a=>a.map(v=>-v);
const sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{const t=[0n,0n,0n,0n,0n];for(let i=0;i<3;i++)for(let j=0;j<3;j++)t[i+j]+=a[i]*b[j];return [t[0]+2n*t[3],t[1]+2n*t[4],t[2]]};
const eq=(a,b)=>a.every((v,i)=>v===b[i]);
const sq=a=>mul(a,a);
const product=a=>a.reduce(mul,one);
const distance=(a,b)=>add(sq(sub(a[0],b[0])),sq(sub(a[1],b[1])));
const c=a=>[BigInt(a),0n,0n];
let presentations=0, coordinates=0, pairLabels=0, comparisons=0, equalities=0, rejected=0;
for(let a=-4;a<=4;a++)for(let b=-4;b<=4;b++)if(b!==0){
  const z=add(c(a),mul(c(b),theta));
  const f=sub(mul(sq(sub(z,c(a))),sub(z,c(a))),c(2*b*b*b));
  const derivative=mul(c(3),sq(sub(z,c(a))));
  if(!eq(f,zero)||eq(derivative,zero))throw Error("simple primitive root");
  for(let s=-5;s<=5;s++){
    const P=Array.from({length:5},(_,i)=>[add(c(i+s),mul(c(i%3-1),theta)),add(c(i*i-s),mul(c((i+s)%4),sq(theta)))]);
    const D=Array.from({length:10},(_,i)=>add(c(i+s),mul(c((i%3)+1),z)));
    if(D.some(d=>eq(d,zero))){rejected++;continue;}
    const H=product(D);
    if(eq(H,zero))throw Error("nonzero common denominator");
    const A=P.flat().map((x,i)=>mul(x,D[i]));
    const N=A.map((x,i)=>mul(x,product(D.filter((_,j)=>i!==j))));
    N.forEach((x,i)=>{if(!eq(x,mul(H,P.flat()[i])))throw Error("coordinate identity");coordinates++});
    const Q=Array.from({length:5},(_,i)=>N.slice(2*i,2*i+2));
    const labels=[];
    for(let i=0;i<5;i++)for(let j=0;j<5;j++){
      const d=distance(P[i],P[j]), n=distance(Q[i],Q[j]);
      if(!eq(n,mul(sq(H),d)))throw Error("scaled numerator");
      labels.push([d,n]);pairLabels++;
    }
    for(const [d,n] of labels)for(const [e,m] of labels){
      if(eq(d,e)!==eq(n,m))throw Error("equality profile");
      if(eq(d,e))equalities++;
      comparisons++;
    }
    presentations++;
  }
}
console.log(JSON.stringify({presentations,coordinates,pairLabels,comparisons,equalities,rejected}));
