function replay(){
  // Independent symbolic verification in Z[S,W], treating T=S²,U=W².
  const mon=(i,j,c=1n)=>new Map(c?[[i+','+j,c]]:[]);
  const add=(a,b)=>{let c=new Map(a);for(const[k,v]of b){let w=(c.get(k)||0n)+v;if(w)c.set(k,w);else c.delete(k)}return c};
  const scale=(a,n)=>new Map([...a].map(([k,v])=>[k,v*n]).filter(([k,v])=>v));
  const sub=(a,b)=>add(a,scale(b,-1n));
  const mul=(a,b)=>{let c=new Map();for(const[k,v]of a)for(const[l,w]of b){let[i,j]=k.split(',').map(Number),[h,t]=l.split(',').map(Number);c=add(c,mon(i+h,j+t,v*w))}return c};
  const sq=a=>mul(a,a);
  let S=mon(1,0),W=mon(0,1),T=sq(S),U=sq(W),Z=add(S,W),Z2=sq(Z);
  const tests=[add(sub(sq(Z2),scale(mul(add(T,U),Z2),2n)),sq(sub(T,U))),
    sub(scale(mul(Z,S),2n),add(Z2,sub(T,U))),
    sub(scale(mul(Z,W),2n),add(Z2,sub(U,T)))];
  if(tests.some(x=>x.size))throw Error("symbolic biquadratic identity");
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a};
  const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]};
  const A=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), M=(a,b)=>q(a[0]*b[0],a[1]*b[1]), D=(a,b)=>A(a,q(-b[0],b[1])), V=(a,b)=>q(a[0]*b[1],a[1]*b[0]), P=a=>M(a,a), eq=(a,b)=>D(a,b)[0]===0n;
  const one=q(1),two=q(2),zero=q(0);
  const dist=(a,b)=>A(P(D(a[0],b[0])),P(D(a[1],b[1])));
  let cases=0,zeroGuards=0,negativeGuards=0,comparisons=0,identities=0;
  for(let a=-6;a<=6;a++)for(let b=1;b<=3;b++)for(let c=-6;c<=6;c++)for(let d=1;d<=3;d++){
    let s=q(a,b),w=q(c,d),t=P(s),u=P(w),z=A(s,w),den=M(two,z);
    if(!den[0]){zeroGuards++;continue}if(den[0]<0n)negativeGuards++;
    let z2=P(z), f=A(D(P(z2),M(M(two,A(t,u)),z2)),P(D(t,u)));
    let ss=V(A(z2,D(t,u)),den),ww=V(A(z2,D(u,t)),den);
    if(!eq(f,zero)||!eq(s,ss)||!eq(w,ww))throw Error("primitive recovery");
    identities+=3;
    let points=(x,y)=>[[x,y],[A(x,one),y],[x,A(y,one)],[A(x,one),A(y,one)],[zero,zero]];
    let orig=points(s,w),recon=points(ss,ww),L=[],R=[];
    for(let i=0;i<5;i++)for(let j=0;j<5;j++){L.push(dist(orig[i],orig[j]));R.push(dist(recon[i],recon[j]));}
    for(let i=0;i<25;i++)for(let j=0;j<25;j++){
      let l=D(L[i],L[j])[0],r=D(R[i],R[j])[0];if((l===0n)!==(r===0n)||(l<0n)!==(r<0n))throw Error("profile");
      comparisons++;
    }
    cases++;
  }
  return {symbolic_identities:tests.length,cases,zeroGuards,negativeGuards,identities,comparisons};
}
console.log(JSON.stringify(replay()));
