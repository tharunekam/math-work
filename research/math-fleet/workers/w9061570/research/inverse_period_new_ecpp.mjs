export function verifyEcppChains(chains, certifySmall) {
  const gcd=(x,y)=>{while(y){const t=x%y;x=y;y=t;}return x<0n?-x:x;};
  const rows=[];
  for(const [requested,chain] of Object.entries(chains)){
    let expect=BigInt(requested);
    for(const raw of chain){
      const [N,t,s,a,coords]=raw,[n,trace,co,A]=[N,t,s,a].map(BigInt);
      const m=n+1n-trace;if(m%co)throw Error("invalid ECPP cofactor");const q=m/co;
      const u=q-1n;
      if(n!==expect||n<5n||q>=n||q<=2n||co<=0n||trace*trace>=4n*n||
          u*u<=n||(u*u+n)**2n<=(2n*u+4n)**2n*n)throw Error("invalid Hasse bound or chain");
      const mod=x=>{const y=x%n;return y<0n?y+n:y;};
      const [x,y]=coords.map(BigInt).map(mod),b=mod(y*y-x*x*x-A*x);
      if(gcd(6n*(4n*A*A*A+27n*b*b),n)!==1n)throw Error("singular reduction");
      const inverse=x=>{let r=n,d=mod(x),t=0n,v=1n;while(d){const k=r/d;[r,d]=[d,r-k*d];[t,v]=[v,t-k*v];}
        if(r!==1n)throw Error("nonunit affine denominator");return mod(t);};
      const add=(P,Q)=>{if(P===null)return Q;if(Q===null)return P;
        const [x1,y1]=P,[x2,y2]=Q;
        if(x1===x2&&mod(y1+y2)===0n)return null;
        if(x1===x2&&y1!==y2)throw Error("ambiguous equal abscissas");
        const l=x1===x2?mod((3n*x1*x1+A)*inverse(2n*y1)):mod((y2-y1)*inverse(x2-x1));
        const x3=mod(l*l-x1-x2);return [x3,mod(l*(x1-x3)-y1)];};
      const mul=(j,P)=>{let R=null,T=P;while(j){if(j%2n)R=add(R,T);j/=2n;if(j)T=add(T,T);}return R;};
      const Q=mul(co,[x,y]);if(Q===null||mul(q,Q)!==null)throw Error("affine order");
      const dbl=R=>{if(R===null)return null;const [X,Y,Z]=R;
        if(Y===0n)return null;if(gcd(Y,n)!==1n)throw Error("nonunit Y");
        const Y2=mod(Y*Y),S=mod(4n*X*Y2),M=mod(3n*X*X+A*Z**4n),X3=mod(M*M-2n*S);
        return [X3,mod(M*(S-X3)-8n*Y2*Y2),mod(2n*Y*Z)];};
      const addBase=R=>{if(R===null)return [x,y,1n];const [X,Y,Z]=R,Z2=mod(Z*Z);
        const U=mod(x*Z2),V=mod(y*Z2*Z),H=mod(U-X),T=mod(V-Y);
        if(H===0n){if(T===0n)return dbl(R);if(mod(V+Y)!==0n)throw Error("ambiguous mixed addition");return null;}
        if(gcd(H,n)!==1n)throw Error("nonunit mixed denominator");
        const H2=mod(H*H),H3=mod(H2*H),W=mod(X*H2),X3=mod(T*T-H3-2n*W);
        return [X3,mod(T*(W-X3)-Y*H3),mod(Z*H)];};
      const mulBase=j=>{let R=null;for(const bit of j.toString(2)){R=dbl(R);if(bit==="1")R=addBase(R);
        if(R!==null&&gcd(R[2],n)!==1n)throw Error("nonunit projective Z");}return R;};
      const R=mulBase(co);
      if(R===null||mulBase(m)!==null)throw Error("projective order");
      if(mod(Q[0]*R[2]**2n)!==R[0]||mod(Q[1]*R[2]**3n)!==R[1])throw Error("coordinate disagreement");
      rows.push({n:n.toString(),q:q.toString(),terminal:false});expect=q;
    }
    if(expect>=2n**64n)throw Error("invalid ECPP tail");
    certifySmall(expect);rows.push({n:expect.toString(),terminal:true});
  }
  return rows;
}
