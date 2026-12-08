function replay(){
  let traces=0,delta=0,injectivity=0,scalar=0,rootSigns=0,residue=0;
  const q=(x,y)=>x*x+3n*y*y,D=576n,pts=[],seen=new Map();
  for(let x=-12n;x<=36n;x+=3n)for(let y=-12n;y<=36n;y+=3n){
    const a=q(x,y),b=q(x-24n,y),c=q(x-12n,y-12n),s=a+b+c;
    if(3n*(a*a+b*b+c*c)-s*s!==2n*D*(s-D))throw Error("trace");
    traces++;
    let key=[a,b,c].join(",");
    if(seen.has(key))throw Error("injectivity");
    seen.set(key,true);injectivity++;
    pts.push({x,y,a,b,c});
  }
  for(const p of pts)for(const t of pts){
    const a=p.a-t.a,b=p.b-t.b,c=p.c-t.c,s=a+b+c;
    if(3n*(a*a+b*b+c*c)-s*s!==6n*D*q(p.x-t.x,p.y-t.y))throw Error("delta");
    delta++;
  }
  for(let R=0n;R<=64n;R++)for(let S=0n;S<=R;S++)for(let T=0n;T<=R;T++){
    const f=(s)=>(R-s)**2n-64n*(2n*R+s-64n);
    if(f(S)-f(T)!==(S-T)*(S+T-2n*R-64n))throw Error("factor");
    if(S<T && !(f(S)>f(T)))throw Error("monotonicity");
    scalar++;
  }
  for(let k=1n;k<=128n;k++){
    const u=4n**k;
    const f=(r,d)=>(u-1n)**2n*r*r-u*(2n*u+1n)*r*d+u*u*d*d;
    if(!(f(0n,1n)>0n&&f(1n,1n)<0n))throw Error("root bracket");
    if(u%3n!==1n)throw Error("residue");
    rootSigns++;
    for(let j=1n;j<=16n;j++){
      const m=3n**j;
      const R=4n**(k%16n),S=R*4n**(j%13n),DD=m*7n,W=2n*R+S-DD;
      if(W%3n!==0n || R%3n!==1n || S%3n!==1n)throw Error("residue transfer");
      residue++;
    }
  }
  return {scope:"exact rational-coordinate identities and arithmetic only; no kernel verdict",triangle_trace_checks:traces,difference_trace_checks:delta,radius_injectivity_checks:injectivity,scalar_factor_and_monotonicity_checks:scalar,dyadic_root_brackets:rootSigns,residue_transfer_checks:residue,failures:0};
}
console.log(JSON.stringify(replay(),null,2));
