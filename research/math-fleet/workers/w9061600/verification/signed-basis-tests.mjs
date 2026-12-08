// Exercise the exact cubic descent nonvacuously on both signed integral points.
function verifySignedBases(radius) {
  const pair=(a,b)=>[BigInt(a),BigInt(b)];
  const same=(x,y)=>x[0]===y[0] && x[1]===y[1];
  const mul=([a,b],[c,d])=>[a*c+82n*b*d,a*d+b*c];
  const cube=z=>mul(mul(z,z),z);
  const conj=([a,b])=>[a,-b];
  const norm=([a,b])=>a*a-82n*b*b;
  const scalar=(a,[x,y])=>[a*x,a*y];
  const abs=n=>n<0n?-n:n;
  const one=pair(1,0),eps=pair(9,1),inv=pair(-9,1),minusInv=pair(9,-1);
  const check=(b,where)=>{if(!b)throw Error(where);};
  const power=(n)=>{
    let z=one,t=n<0?inv:eps;
    for(let j=Math.abs(n);j;j=Math.floor(j/2)){if(j%2)z=mul(z,t);t=mul(t,t);}
    return z;
  };
  const unitClass=(alpha,w,E)=>{
    let current=E,sign=1n,j=0,steps=0;
    while(current[1]!==0n){
      const plus=mul(eps,current),minus=mul(minusInv,current);
      if(abs(plus[1])<abs(current[1])) { current=plus; j--; }
      else { check(abs(minus[1])<abs(current[1]),'quadratic descent'); current=minus; sign=-sign; j++; }
      check(same(E,scalar(sign,mul(power(j),current))),'unit invariant');
      steps++;
    }
    check(abs(current[0])===1n,'unit at zero');
    sign*=current[0];
    const r=((-j+1)%3+3)%3-1;
    const z=scalar(sign,mul(w,power((-j-r)/3)));
    check(same(alpha,mul(cube(z),power(r))),'reconstructed alpha');
    check(same(z,one),'exact Thue unit');
    const a=z[0],b=z[1],p=r===1?a+9n*b:a-9n*b,q=r===1?b:-b;
    check(r!==0 && p*p*p+3n*p*q*q-18n*q*q*q===1n,'Thue coefficient');
    check(r===Number(alpha[0]/9n),'orientation of the signed solution');
    return {r,steps};
  };
  const form=(x,y,u,v)=>y*u*u+2n*x*u*v+y*y*v*v;
  const mixed=(x,y,u,v,s,t)=>y*u*s+x*(u*t+v*s)+y*y*v*t;
  const vec=(x,y,u,v)=>[y*u+x*v,v];
  const quotient=(x,y,u,v)=>[x*u**3n+3n*y*y*u*u*v+3n*x*y*u*v*v+(x*x+82n)*v**3n,
                              -(u**3n)+3n*y*u*v*v+2n*x*v**3n];
  const rows=[];
  for(const x of [-9n,9n]){
    const y=-1n,alpha=[x,1n],hist={},exponents={};
    let bases=0,reduced=0,unitBases=0,maxSteps=0;
    for(let U=-radius;U<=radius;U++)for(let V=-radius;V<=radius;V++)
      for(let S=-radius;S<=radius;S++)for(const T of (U===0 ?
        (V*S===-1?Array.from({length:2*radius+1},(_,q)=>q-radius):[]) : [(1+V*S)/U])){
        if(!Number.isInteger(T)||Math.abs(T)>radius)continue;
        const [u,v,s,t]=[U,V,S,T].map(BigInt);
        const w=vec(x,y,u,v),z=vec(x,y,s,t),E=quotient(x,y,u,v),F=quotient(x,y,s,t);
        const A=form(x,y,u,v),b=mixed(x,y,u,v,s,t),C=form(x,y,s,t),B=[b,1n];
        check(b*b-A*C===82n,'discriminant');
        check(norm(w)===y*A && same(mul(conj(w),z),scalar(y,B)),'norm and orientation');
        check(same(cube(w),mul(alpha,E)) && same(cube(z),mul(alpha,F)),'cubic quotients');
        check(norm(E)===A**3n && same(mul(w,B),scalar(A,z)),'scalar bridge');
        check(same(mul(E,cube(B)),scalar(A**3n,F)),'cubic divisibility');
        if(abs(A)===1n){
          const {r,steps}=unitClass(alpha,w,E); maxSteps=Math.max(steps,maxSteps);
          exponents[r]=(exponents[r]||0)+1;unitBases++;
          if(2n*abs(b)<=abs(A)){reduced++; hist[A]=(hist[A]||0)+1;}
        }
        bases++;
      }
    check(reduced>0 && unitBases>0 && bases>unitBases,'nonvacuous basis coverage');
    let powerCases=0,maxPowerSteps=0;
    for(let k=-64;k<=64;k++)for(const sign of [1n,-1n]){
      const w=scalar(sign,power(k));
      const v=w[1],u=x*v-w[0];
      check(same(vec(x,y,u,v),w),'integral vector for a prescribed unit');
      const E=quotient(x,y,u,v);
      check(same(cube(w),mul(alpha,E)) && norm(E)===form(x,y,u,v)**3n,'large prescribed cubes');
      const c=unitClass(alpha,w,E);
      maxPowerSteps=Math.max(c.steps,maxPowerSteps);powerCases++;
    }
    rows.push({X:Number(x),Y:-1,unimodularBases:bases,principalLeadingCoefficient:unitBases,
      reducedPrincipalBases:reduced,reducedLeadingSigns:hist,unitClassExponents:exponents,
      longestGridDescent:maxSteps,prescribedUnitCases:powerCases,longestPrescribedDescent:maxPowerSteps});
  }
  return {coordinateRadius:radius,discriminantQuarter:82,points:rows};
}
console.log(JSON.stringify(verifySignedBases(31), null, 2));
