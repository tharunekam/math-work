function fraction37Witness(m,trialLimit=300) {
  const Q=2**m,n=Q-1;
  if(m%3===0) return {m,eligible:false};
  function rem(x,b) {
    while(x && Math.clz32(x)<=Math.clz32(b)) x^= b<<(Math.clz32(b)-Math.clz32(x));
    return x;
  }
  function modgcd(x,y) {while(y){[x,y]=[y,rem(x,y)]}return x;}
  let modulus=Q+1;
  function mult(x,y) {
    let z=0;
    while(y) {if(y&1)z^=x; y>>>=1;x<<=1;if(x&Q)x^=modulus;}
    return z;
  }
  for(;;modulus+=2) {
    let X=rem(2,modulus),z=X,ok=true;
    for(let i=1;i<=m;i++){z=mult(z,z);if(i<=m/2&&modgcd(z^X,modulus)!==1){ok=false;break}}
    if(ok&&z===X)break;
  }
  function pow(x,e) {let z=1;while(e){if(e%2)z=mult(z,x);e=Math.floor(e/2);if(e)x=mult(x,x)}return z;}
  function modInv(x) {return pow(x,Q-2);}
  let d=1;
  if(n>1) {let j=0;while((3+j*n)%7!==0)j++;d=(3+j*n)/7;d%=n;if(!d)d=n;} else d=1;
  if(m<=14) {
    const counts=new Uint16Array(Q); let max=0,y=0;
    for(let x=0;x<Q;x++){const v=pow(x,d)^pow(x^1,d);const c=++counts[v];if(c>max){max=c;y=v;}}
    const roots=[];
    for(let x=0;x<Q;x++)if((pow(x,d)^pow(x^1,d))===y)roots.push(x);
    return {m,eligible:true,modulus,d,exact:max,y,roots};
  }
  function trim(x){while(x.length&&x[x.length-1]===0)x.pop();return x;}
  function add(x,y){return trim(Array.from({length:Math.max(x.length,y.length)},(_,i)=>(x[i]||0)^(y[i]||0)));}
  function monic(F){F=trim(F);if(!F.length||F[F.length-1]===1)return F;const inv=modInv(F[F.length-1]);return F.map(x=>mult(inv,x));}
  function divide(f,g){let a=f.slice(),q=[];while(a.length>=g.length) {
    const c=a[a.length-1],h=a.length-g.length;q[h]=c;
    for(let k=0;k<g.length;k++)a[h+k]^=mult(c,g[k]);trim(a);
  }return {rem:a,q:Array.from({length:q.length},(_,i)=>q[i]||0)};}
  function gcd(f,g){let a=f,b=g;while(b.length) {[a,b]=[monic(b),divide(a,monic(b)).rem];}return monic(a);}
  function sqmod(v,f){const a=Array(2*v.length).fill(0);for(let i=0;i<v.length;i++)a[2*i]=mult(v[i],v[i]);return divide(trim(a),f).rem;}
  function tracePoly(v,f) {let s=[];for(let i=0;i<m;i++){s=add(s,v);v=sqmod(v,f);}return s;}
  function splitLinear(F) {
    if(F.length===2)return [F[0]];
    if(F.length<2)return [];
    for(let i=0;i<m;i++){
      const g=gcd(F,tracePoly([0,2**i],F));
      if(g.length>1&& g.length<F.length)return splitLinear(g).concat(splitLinear(divide(F,g).q));
    }
    throw Error("inseparable linear roots");
  }
  function artin(z) {return splitLinear([z,1,1]);}
  let state=0x9312ad7^m;
  function sample(){state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%Q}
  for(let trial=1;trial<=trialLimit;trial++) {
    const v=sample();if(v<2)continue;
    let F=Array(10).fill(0);for(let i=0;i<8;i++)F[i]=1;
    for(const i of [0,1,2,5,6,7,9])F[i]^=v;F=monic(F);
    let X=[0,1]; for(let i=0;i<m;i++)X=sqmod(X,F);
    const g=gcd(F,add(X,[0,1]));if(g.length<4)continue;
    const roots=[];
    for(const z of splitLinear(g)){
      let trace=0,c=z;for(let i=0;i<m;i++){trace^=c;c=mult(c,c);}
      if(trace!==0)continue;
      for(const u of artin(z)) {
        if(u===0)continue;
        const w=mult(u^1,modInv(u)),wb=pow(w,7),x=mult(wb,modInv(1^wb));
        roots.push(x);
      }
    }
    if(roots.length<6)continue;
    const y=pow(roots[0],d)^pow(roots[0]^1,d);
    if(pow(y,7)!==v||new Set(roots).size!==roots.length||roots.some(x=>(pow(x,d)^pow(x^1,d))!==y))throw Error("replay failed");
    return {m,eligible:true,modulus,d,trial,y,seventh_power:v,roots};
  }
  return {m,eligible:true,modulus,d,trialLimit,missing:true};
}
console.log(JSON.stringify(Array.from({length:29},(_,i)=>i+1).filter(m=>m%3).map(m=>fraction37Witness(m)),null,2));
