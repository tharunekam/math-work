function auditNormRatio(logQ,h,j) {
  const Q=2**logQ, q=Q**h, N=q*q, n=N-1, degree=2*logQ*h;
  if(degree>20)throw Error("small independent audit supports degree at most 20");
  function gcdInt(a,b){while(b)[a,b]=[b,a%b];return a;}
  if(h%2!==1||gcdInt(j,h)!==1)throw Error("wrong tower");
  function remainder(a,b){
    while(a&&Math.clz32(a)<=Math.clz32(b))a^=b<<(Math.clz32(b)-Math.clz32(a));
    return a;
  }
  function polynomialGcd(a,b){while(b)[a,b]=[b,remainder(a,b)];return a;}
  let modulus=N+1;
  function polyMul(x,y){let z=0;while(y){if(y&1)z^=x;y>>=1;x<<=1;if(x&N)x^=modulus;}return z;}
  for(;;modulus+=2){
    let X=remainder(2,modulus),z=X,ok=true;
    for(let i=1;i<=degree;i++){z=polyMul(z,z);if(i<=degree/2 && polynomialGcd(z^X,modulus)!==1){ok=false;break;}}
    if(ok&&z===X)break;
  }
  function polyPow(a,p){let z=1;while(p){if(p%2)z=polyMul(z,a);p=Math.floor(p/2);if(p)a=polyMul(a,a);}return z;}
  let nn=n;const factors=[];
  for(let p=2;p*p<=nn;p++)if(nn%p===0){factors.push(p);while(nn%p===0)nn/=p;}
  if(nn>1)factors.push(nn);
  let gen=2;while(factors.some(p=>polyPow(gen,n/p)===1))gen++;
  const log=new Uint32Array(N),ex=new Uint32Array(2*n);let x=1;
  for(let i=0;i<n;i++){log[x]=i;ex[i+n]=ex[i]=x;x=polyMul(x,gen);}
  function mul(x,y){return x&&y?ex[log[x]+log[y]]:0;}
  function div(x,y){if(!y)throw Error("division by zero");return x?ex[log[x]+n-log[y]]:0;}
  function power(x,p){return x?ex[(log[x]*(p%n))%n]:p?0:1;}
  function sqrt(x){return power(x,N/2);}
  function sigma(x){return power(x,Q**j);}
  function subfield(size){return [0,...Array.from({length:size-1},(_,i)=>ex[i*n/(size-1)])];}
  const base=subfield(Q),K=subfield(q),E=subfield(Q*Q),ground=new Set(base),quad=new Set(E);
  const Cvalues=base.filter(c=>{let t=0,v=c;for(let i=0;i<logQ;i++){t^=v;v=mul(v,v);}return t===1;});
  function trace(x){let t=0;for(let i=0;i<logQ;i++){t^=x;x=mul(x,x);}return t;}
  const out=new Map(),keys=new Map();
  for(const y of E)if(!ground.has(y)){
    const Y=mul(y,y),Yc=power(Y,Q),p=Y^Yc,C=div(mul(Y,Yc),mul(p,p));
    const key=p+","+C;let pair=keys.get(key);if(!pair)keys.set(key,pair=[]);pair.push({y,Y});
    out.set(y,{baseline:[],predicted:new Set(),p,C});
  }
  const d=1+(q+1)*(((q-1-((Q**j+1)%(q-1))) * (q/2))%(q-1));
  if(d%(q+1)!==1 || (d+(Q**j))%(q-1)!==0)throw Error("exponent congruences");
  for(let x=0;x<N;x++){
    const y=power(x,d)^power(x^1,d);if(out.has(y))out.get(y).baseline.push(x);
  }
  let rows=0,properRows=0;
  for(const r of K){
    if(ground.has(r))continue;
    let R=1,u=r;
    for(let i=0;i<h;i++){R=i%2?div(R,u):mul(R,u);u=sigma(u);}
    const r2=mul(r,r),Rs=sigma(R),rs=sigma(r);
    if(mul(R,Rs)!==r2||R===1||R===r||R===r2)throw Error("nonsingularity");
    const A=r2^R,B=r^R,K0=div(mul(mul(r^1,rs^1),mul(R^1,Rs^1)),r2);
    for(const W of K){
      if(!W)continue;
      const C=div(mul(A,mul(W,W))^mul(B,W),1^R);
      if(!Cvalues.includes(C))continue;
      const T=mul(r,W),Z=(W^T)^1;
      if(!Z)throw Error("quadratic degeneracy");
      const p2=div(mul(K0,sigma(W)),mul(W,mul(Z,sigma(Z))));
      if(!ground.has(p2))continue;
      const p=sqrt(p2),key=p+","+C;
      if(!keys.has(key))throw Error("missing conjugate target");
      rows++;
      if(Array.from({length:h-1},(_,i)=>i+1).some(e=>h%e===0&&e>1&&power(r,Q**e)===r))properRows++;
      for(const {y,Y} of keys.get(key)){
        const x=sqrt(div(Y^mul(p,T),mul(p,W^T))),result=out.get(y).predicted;
        if(quad.has(x)||result.has(x)||(power(x,d)^power(x^1,d))!==y)throw Error("wrong or duplicate nonground input");
        result.add(x);
      }
    }
  }
  let background=0,large=0;const histogram={};
  for(const [y,v] of out.entries()){
    const expectedE=trace(div(1,mul(v.p,v.C)))===0?2:0;
    const es=v.baseline.filter(x=>quad.has(x));
    if(es.length!==expectedE)throw Error("E trace criterion");
    for(const x of es)v.predicted.add(x);
    if(v.baseline.length!==v.predicted.size || !v.baseline.every(x=>v.predicted.has(x)))throw Error("set mismatch");
    background+=expectedE;large=Math.max(large,v.baseline.length);
    histogram[v.baseline.length]=(histogram[v.baseline.length]||0)+1;
  }
  return {Q,h,j,degree,modulus,d,nonGroundTargets:out.size,matchingRows:rows,properSubfieldRows:properRows,Einputs:background,maximum:large,histogram};
}

const expected=require('./results.json');
const actual=expected.cases.map(([logQ,h,j])=>auditNormRatio(logQ,h,j));
if(JSON.stringify(actual)!==JSON.stringify(expected.rows)) throw Error('archived rows disagree');
console.log(JSON.stringify({verified:true,cases:actual.length,rows:actual},null,2));
