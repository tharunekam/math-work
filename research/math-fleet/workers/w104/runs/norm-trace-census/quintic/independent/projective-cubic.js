"use strict";
function projectiveCensus(logQ,h,j) {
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
  const tSection=new Map(),cSection=new Map(),baseAS=[];
  for(const t of K){const key=t^sigma(t); if(!tSection.has(key))tSection.set(key,t);}
  for(const c of base){const key=mul(c,c)^c;if(!cSection.has(key)){cSection.set(key,c);baseAS.push(key);}}
  function trK(x){let a=0;for(let i=0;i<h;i++){a^=x;x=sigma(x);}return a;}
  function trBinary(x){let a=0;for(let i=0;i<logQ*h;i++){a^=x;x=mul(x,x);}return a;}
  function polynomial(a,roots){let p=[a];for(const b of roots){
    const out=Array(p.length+1).fill(0);
    for(let i=0;i<p.length;i++){out[i]^=mul(p[i],b);out[i+1]^=p[i];}p=out;
  }return p;}
  function value(p,z){let v=0;for(let i=p.length-1;i>=0;i--)v=mul(v,z)^p[i];return v;}
  function trimPoly(a){while(a.length && !a[a.length-1])a.pop();return a;}
  function addPoly(a,b){return trimPoly(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)^(b[i]||0)));}
  function monicPoly(a){a=trimPoly(a.slice());if(a.length && a[a.length-1]!==1){const v=a[a.length-1];a=a.map(x=>div(x,v));}return a;}
  function dividePoly(a,b){const v=a.slice(),p=[];b=monicPoly(b);
    if(!b.length)throw Error("zero polynomial divisor");
    while(v.length>=b.length){const c=v[v.length-1],k=v.length-b.length;p[k]=c;
      for(let i=0;i<b.length;i++)v[i+k]^=mul(c,b[i]);trimPoly(v);
    }
    return {rem:v,quot:Array.from({length:p.length},(_,i)=>p[i]||0)};
  }
  function gcdPoly(a,b){a=monicPoly(a);b=monicPoly(b);while(b.length)[a,b]=[b,monicPoly(dividePoly(a,b).rem)];return a;}
  function squareMod(a,P){const v=Array(2*a.length).fill(0);for(let i=0;i<a.length;i++)v[2*i]=mul(a[i],a[i]);return dividePoly(trimPoly(v),P).rem;}
  function traceMod(a,P){let T=[],v=dividePoly(a,P).rem;
    for(let i=0;i<logQ;i++){T=addPoly(T,v);v=squareMod(v,P);}return {trace:T,qPower:v};}
  function rootsOverBase(H){H=monicPoly(H);if(H.length<2)return [];if(H.length===2)return [H[0]];
    for(let i=0;i<logQ;i++){const gamma=base[1+i],G=gcdPoly(H,traceMod([0,gamma],H).trace);
      if(G.length>1 && G.length<H.length)return rootsOverBase(G).concat(rootsOverBase(dividePoly(H,G).quot));
    }
    throw Error("trace basis failed to separate ground roots");
  }
  let candidates=0, rareInputs=0, foldedRows=0, observedMax=0, maxTraceZero=0;
  const projectiveRepresentatives=new Set(), projective=[];
  for(const x0 of K){if(!x0||projectiveRepresentatives.has(x0))continue;
    for(const a of base){if(!a)continue;const X=mul(a,x0);projectiveRepresentatives.add(X);projective.push({X,x0,a});}}
  for(const {X,x0,a:scale} of projective){const tx=trK(X), ix=trK(div(1,X));
    let choices=ix?[div(tx,ix)]:tx?[]:Cvalues;
    if(!ix&&!tx)rareInputs++;
    for(const C of choices){
      if(!Cvalues.includes(C))continue;
      const lambda=X^div(C,X);
      if(!lambda)continue;
      const lambda0=div(lambda,scale),ts0=tSection.get(lambda0),t0=ts0===undefined?undefined:mul(scale,ts0);if(t0===undefined)throw Error("relative trace criterion failed");
      const s0=mul(t0,t0)^t0,ss=sigma(s0),V=mul(1^lambda,X),Vs=sigma(V);
      const a=div(mul(X,X),mul(V,Vs)), B=s0^V,Bs=sigma(B);
      const P=polynomial(a,[ss,ss,B,Bs]),G=P.map(c=>c^sigma(c));
      if(!G.some(Boolean)||trBinary(ss)!==0||trBinary(B)!==1||trBinary(Bs)!==1)throw Error("quartic trace degeneracy");
      const L=mul(mul(X,X),sigma(Vs)),R=mul(mul(sigma(X),sigma(X)),V),ss2=sigma(ss),Bss=sigma(Bs);
      const cubic=addPoly(polynomial(L,[ss,ss,B]),polynomial(R,[ss2,ss2,Bss]));
      if(!cubic.length||cubic.length>4)throw Error("cubic degeneracy");
      const beta=Cvalues[0],C0=div(C,mul(scale,scale)),u2u=mul(scale,sqrt(C0))^beta;
      if(!cSection.has(u2u))throw Error("projective trace parameter missed");
      for(const z of baseAS){const z0=cSection.get(z);if((value(cubic,z)===0)!==(value(G,z)===0))throw Error("bad cancellation");
        const sc2=mul(scale,scale),sp=mul(sc2,mul(ts0,ts0))^mul(scale,ts0),v0=mul(x0,1^mul(scale,lambda0)),bp=sp^mul(scale,v0),lp=mul(mul(x0,x0),sigma(sigma(v0))),rp=mul(mul(sigma(x0),sigma(x0)),v0);
        const vv=mul(lp,mul(mul(sigma(sp)^z,sigma(sp)^z),bp^z))^mul(rp,mul(mul(sigma(sigma(sp))^z,sigma(sigma(sp))^z),sigma(sigma(bp))^z));
        if(mul(mul(sc2,scale),vv)!==value(cubic,z))throw Error("wrong projective homogenization");
      }
      const gm=monicPoly(cubic),tf=traceMod([0,1],gm);
      const total=gcdPoly(gm,addPoly(tf.qPower,[0,1])).length-1;
      const surviving=rootsOverBase(gcdPoly(gm,tf.trace));
      const traceZero=surviving.length;
      for(const z of surviving){
        if(value(G,z)||!cSection.has(z))throw Error("quartic root recovery");
        foldedRows++;
        const t=t0^cSection.get(z),ts=sigma(t),W=div(mul(ts,X),t^1),T=div(mul(ts^1,X),t);
        const pinv2=value(P,z); if(!pinv2||!ground.has(pinv2))throw Error("ground quartic");
        const p=div(1,sqrt(pinv2));
        for(const {y,Y} of keys.get(p+","+C)){
          const x=sqrt(div(Y^mul(p,T),mul(p,W^T))), result=out.get(y).predicted;
          if(quad.has(x)||result.has(x)||result.has(x^1)||(power(x,d)^power(x^1,d))!==y)
            throw Error("bad reconstructed folded pair");
          result.add(x);result.add(x^1);
        }
      }
      if(total>3)throw Error("cubic exceeded three roots");
      observedMax=Math.max(total,observedMax);maxTraceZero=Math.max(traceZero,maxTraceZero);candidates++;
    }
  }
  for(const [y,v] of out){
    const es=v.baseline.filter(x=>quad.has(x));
    if(es.length!==(trace(div(1,mul(v.p,v.C)))===0?2:0))throw Error("E fibre");
    for(const x of es)v.predicted.add(x);
    if(v.baseline.length!==v.predicted.size||!v.baseline.every(x=>v.predicted.has(x)))throw Error("missing original input");
  }
  return {Q,h,j,degree,candidates,rareInputs,foldedRows,maximumCubicGroundRoots:observedMax,maximumCubicTraceZeroRoots:maxTraceZero};
}
for(const args of [[1,1,1],[2,1,1],[3,1,1],[1,3,1],[1,5,1],[1,5,2],[1,7,3],[1,9,1],[1,9,2],[1,9,4],[1,9,5],[1,9,7],[1,9,8],[2,3,1],[2,3,2],[2,5,1],[2,5,2],[2,5,3],[2,5,4],[3,3,1],[3,3,2]])console.log(JSON.stringify(projectiveCensus(...args)));
