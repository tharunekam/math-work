const ellipticPrimality = {
  mod(x,n) { const r=x%n; return r<0n?r+n:r; },
  gcd(a,b) { while(b!==0n) [a,b]=[b,a%b]; return a<0n?-a:a; },
  inverse(x,n) {
    let a=this.mod(x,n), b=n, u=1n, v=0n;
    while(b!==0n) { const q=a/b; [a,b]=[b,a-q*b]; [u,v]=[v,u-q*v]; }
    if(a!==1n) throw Error("A curve addition encountered a nonunit denominator");
    return this.mod(u,n);
  },
  add(P,Q,n) {
    if(P===null)return Q;
    if(Q===null)return P;
    const [x,y]=P,[s,t]=Q;
    if(x===s && this.mod(y+t,n)===0n)return null;
    let slope;
    if(x===s) {
      if(y!==t)throw Error("Ambiguous equal-x curve pair over the composite ring");
      slope=3n*x*x*this.inverse(2n*y,n);
    } else {
      slope=(t-y)*this.inverse(s-x,n);
    }
    slope=this.mod(slope,n);
    const X=this.mod(slope*slope-x-s,n);
    return [X,this.mod(slope*(x-X)-y,n)];
  },
  multiply(k,P,n) {
    let result=null, addition=P;
    while(k!==0n) {
      if(k&1n)result=this.add(result,addition,n);
      k>>=1n;
      if(k!==0n)addition=this.add(addition,addition,n);
    }
    return result;
  },
  verify({n,q,b,x,y,cofactor},verifyPrime) {
    n=BigInt(n); q=BigInt(q); b=BigInt(b); x=BigInt(x); y=BigInt(y); cofactor=BigInt(cofactor);
    if(n<=3n || n%2n===0n || q<3n || q>=n || cofactor<=0n || b<0n || b>=n ||
       x<0n || x>=n || y<0n || y>=n)throw Error("Invalid curve bounds");
    verifyPrime(q);
    if(this.gcd(6n*b,n)!==1n)throw Error("Bad reduction at a divisor of n");
    if(this.mod(y*y-x*x*x-b,n)!==0n)throw Error("Point is outside supplied curve");
    if((q-1n)*(q-1n)<=4n*n)throw Error("Curve-order lower bound is insufficient");
    const Q=this.multiply(cofactor,[x,y],n);
    if(Q===null || this.multiply(q,Q,n)!==null)throw Error("Point has wrong order");
    return {q:String(q),Q:Q.map(String),squared_gap:String((q-1n)*(q-1n)-4n*n)};
  }
};

function checkEllipticPrime(n,q,b,x,y,certifyPrime) {
  n=BigInt(n); q=BigInt(q); b=BigInt(b); x=BigInt(x); y=BigInt(y);
  const mod=v=>((v%n)+n)%n;
  const gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r;}return a<0n?-a:a;};
  if(n<=3n || q<3n || q>=n || x<0n || y<0n || b<0n || x>=n || y>=n ||
      b>=n || gcd(6n*b,n)!==1n || mod(y*y-x*x*x-b)!==0n)throw Error("invalid curve or point");
  if((q-1n)**2n<=4n*n)throw Error("order is insufficient");
  certifyPrime(q);
  let state=null;
  const dbl=P=>{
    if(P===null)return null;
    const [X,Y,Z]=P;
    if(mod(Y)===0n)return null;
    if(gcd(Y,n)!==1n)throw Error("nonunit in doubling");
    const Y2=mod(Y*Y), S=mod(4n*X*Y2), M=mod(3n*X*X);
    const TX=mod(M*M-2n*S), TY=mod(M*(S-TX)-8n*Y2*Y2);
    return [TX,TY,mod(2n*Y*Z)];
  };
  const addBase=P=>{
    if(P===null)return [x,y,1n];
    const [X,Y,Z]=P,Z2=mod(Z*Z),U=mod(x*Z2),V=mod(y*Z2*Z);
    const H=mod(U-X),R=mod(V-Y);
    if(H===0n){
      if(R===0n)return dbl(P);
      if(mod(V+Y)!==0n)throw Error("mixed exceptional addition");
      return null;
    }
    if(gcd(H,n)!==1n)throw Error("nonunit in addition");
    const H2=mod(H*H),H3=mod(H*H2),W=mod(X*H2);
    const TX=mod(R*R-H3-2n*W),TY=mod(R*(W-TX)-Y*H3);
    return [TX,TY,mod(Z*H)];
  };
  let doubles=0, additions=0;
  for(const bit of q.toString(2)){
    state=dbl(state);doubles++;
    if(bit==="1"){state=addBase(state);additions++;}
    if(state!==null && gcd(state[2],n)!==1n)throw Error("nonunit final projective coordinate");
  }
  if(state!==null)throw Error("qQ is not the point at infinity");
  return {doubles,additions,order:String(q)};
}

export { ellipticPrimality, checkEllipticPrime };
