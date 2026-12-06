'use strict';

function jacobianWords(row, radius, basis) {
  const {m,T,g,A,E,j}=Object.fromEntries(Object.entries(row).map(([k,v])=>[k,BigInt(v)]));
  const a=g*A,b=g*E,N=1n+2n*m*E,s=j<0n?-1n:1n;
  let P=1n,Q=1n;
  for(let i=0n;i<s*j;i++)[P,Q]=[N*P+s*a*Q,s*b*P+N*Q];
  const P1=N*P+a*Q,Q1=b*P+N*Q,u=(P*P-1n)/a,v=(P1*P1-1n)/a,w=N*u+P*Q;
  const C=(a+b+2n*(N+1n)*w)/g,reg=g*w/(m*E),D=A*E*C,B=A*E+A*C+E*C,F=A+E+C;
  const raw=[[0n,1n],[m,T*((N+1n)*P+a*Q)/2n],[g*u,P*Q*(u+w)],[g*v,P1*Q1*(v+w)],[reg,1n+C*reg]];
  const h=BigInt(Math.round(Math.sqrt(Number(m))));
  if(h*h!==m)throw Error("square height expected");
  const scale = basis==="half" ? h : basis==="small" ? m*g : 1n;
  const coeff=scale**4n*27n*(3n*D*F-B*B), constant=scale**6n*27n*(2n*B**3n-9n*B*D*F+27n*D*D);
  const points=raw.map(([x,y])=>[scale**2n*(9n*D*x+3n*B),scale**3n*27n*D*y]);
  if(basis==="small"){
    const chord=v+(1n-N)*w-N*u;
    const qx=scale**2n*(9n*A+3n*m*B)/m;
    const qy=-27n*scale**2n*(scale*D+A*chord);
    points.push([qx,qy]);
  }
  if(basis==="half"){
    function root(z){
      let a=1n<<BigInt(Math.ceil(z.toString(2).length/2));
      for(;;){const b=(a+z/a)/2n;if(b>=a){if(a*a!==z)throw Error("non-square Kummer coordinate");return a}a=b}
    }
    let ra=root(A+m*E*C),re=root(A*(1n+m*C)),rc=root(A*(1n+m*E));
    const chord=v+(1n-N)*w-N*u;
    const yNumerator=-(h**3n)*D*g-h*A*chord;
    if(yNumerator%g)throw Error("nonintegral scaled point");
    const ys=yNumerator/g;
    if(ra*re*rc!==-ys)ra=-ra;
    if(ra*re*rc!==-ys)throw Error("incorrect sign of Kummer radicals");
    const pair=ra*re+ra*rc+re*rc;
    const qx=9n*(A+pair)+3n*m*B;
    const qy=27n*(ra*re*rc-(ra+re+rc)*pair);
    const sx=9n*A+3n*m*B, sy=27n*ys;
    const l=3n*qx*qx+coeff, den=2n*qy;
    if(l*l!==den*den*(sx+2n*qx)||l*(qx-sx)!==den*(sy+qy))throw Error("halving failed");
    points.push([qx,qy]);
  }
  for(const [x,y] of points)if(y*y!==x*x*x+coeff*x+constant)throw Error("short curve transformation");
  const chosen = (basis === "small" || basis === "half") ? points[5] : basis === "next" ? points[3] : points[2];
  points.splice(2,points.length-2,chosen);
  const seen=new Set(raw.map(([x])=>x)),hits=[];let words=0,tests=0,infinities=0;
  function add(J, point, sign) {
    const [x,y0]=point,y=sign*y0;
    if(!J)return[x,y,1n];
    const [X,Y,Z]=J,Z2=Z*Z,H=x*Z2-X,R=y*Z*Z2-Y;
    if(H===0n){
      if(R!==0n||Y===0n)return null;
      const yy=Y*Y,S=4n*X*yy,M=3n*X*X+coeff*Z2*Z2,X3=M*M-2n*S;
      return[X3,M*(S-X3)-8n*yy*yy,2n*Y*Z];
    }
    const HH=H*H,HHH=HH*H,V=X*HH,X3=R*R-HHH-2n*V;
    return[X3,R*(V-X3)-Y*HHH,Z*H];
  }
  function record(n,d,word,translate) {
    tests++;
    if(d<0n){d=-d;n=-n}
    if(d<=0n||n<=0n||n%d!==0n)return;
    const x=n/d;
    if(!seen.has(x)){seen.add(x);hits.push({word:[...word],translate,x:x.toString()})}
  }
  function visit(J,word,last,priorSign) {
    if(word.length){
      words++;
      if(J){
        const Z2=J[2]*J[2],n=J[0]-3n*B*scale**2n*Z2,d=9n*D*scale**2n*Z2;
        record(n,d,word,0);
        for(const [U,V,W,label] of [[A,E,C,1],[E,A,C,2],[C,A,E,3]])
          record((U-V-W)*d-V*W*n,V*W*(d+U*n),word,label);
      }else infinities++;
    }
    if(word.length===radius)return;
    for(let i=last;i<points.length;i++){
      const signs=word.length===0?[1n]:i===last?[priorSign]:[1n,-1n];
      for(const s of signs)visit(add(J,points[i],s),[...word,Number(s)*(i+1)],i,s);
    }
  }
  let kummer = null;
  if (basis === 'half') {
    const torsion = [A,E,C].map(u=>3n*B*m-9n*m*(D/u));
    const base = [...points, [torsion[0],0n], [torsion[1],0n]];
    const good=[], zero=[];
    function isSquare(z) {
      if(z<0n)return false;
      const r16=Number(z%16n); if(![0,1,4,9].includes(r16))return false;
      for(const p of [3n,5n,7n,11n,13n]) {
        const n=z%p; let possible=false;for(let i=0n;i<=p/2n;i++)if(i*i%p===n){possible=true;break}if(!possible)return false;
      }
      if(z<2n)return true;
      let a=1n<<BigInt(Math.ceil(z.toString(2).length/2));
      for(;;){const b=(a+z/a)/2n;if(b>=a)return a*a===z;a=b}
    }
    for(let mask=1;mask<32;mask++){
      let p=null;for(let i=0;i<5;i++)if(mask&(1<<i))p=add(p,base[i],1n);
      if(!p){zero.push(mask);continue}
      const [x,y,z]=p;
      if(torsion.every(e=>isSquare(x-e*z*z)))good.push(mask);
    }
  
    kummer={divisible_masks:good,infinity_masks:zero};
  }
  visit(null,[],0,1n);
  return{row,radius,words,tests,infinities,hits,kummer};
}

function progressionCertificate(){
 const h=3n,m=h*h,T=19n,Beta=(m-1n)/2n,g=h*(m-1n),A=(T*T-1n)/m,E=(Beta*Beta*A-1n)/m,j=-(h+1n)/2n;
 const a=g*A,b=g*E,N=1n+2n*m*E;
 let P=1n,Q=1n;for(let k=0n;k< -j;k++)[P,Q]=[N*P-a*Q,-b*P+N*Q];
 const P1=N*P+a*Q,u=(P*P-1n)/a,v=(P1*P1-1n)/a,w=N*u+P*Q;
 const C=(a+b+2n*(N+1n)*w)/g,D=A*E*C,B=A*E+A*C+E*C,chord=v+(1n-N)*w-N*u;
 const R=[[A,P],[E,Q],[C,u+w]].map(([G,S])=>{
   const n=h*(g*G-chord),den=g*S;if(n%den)throw Error('signed radical denominator');return n/den;});
 const Y=-(h**3n)*D-h*A*chord/g;
 if(R[0]*R[1]*R[2]!==-Y)R[0]=-R[0];
 if(R[0]*R[1]*R[2]!==-Y)throw Error('signed radical orientation');
 const z=R[0]*R[1]+R[0]*R[2]+R[1]*R[2], YL=R[0]*R[1]*R[2]-(R[0]+R[1]+R[2])*z;
 const scaleX=x=>9n*m*D*x+3n*m*B,scaleY=y=>27n*h**3n*D*y;
 const roots=[A,E,C].map(t=>3n*m*B-9n*m*(D/t)),free=[[scaleX(0n),scaleY(1n)],[scaleX(m),scaleY(T*((N+1n)*P+a*Q)/2n)],[9n*(A+z)+3n*m*B,27n*YL],[roots[0],0n],[roots[1],0n]];
 const ca=27n*m**2n*(3n*D*(A+E+C)-B*B),cb=27n*m**3n*(2n*B**3n-9n*B*D*(A+E+C)+27n*D*D);
 if(free.some(([x,y])=>y*y!==x*x*x+ca*x+cb))throw Error('bad base');
 const todo=new Set(Array.from({length:31},(_,i)=>i+1)),evidence=[],gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
 let period=2n,tm=1n;for(let p=5;p<=1009&&todo.size;p+=2){
  let prime=true;for(let k=3;k*k<=p;k+=2)if(p%k===0)prime=false;if(!prime)continue;
  const pp=BigInt(p),mod=x=>(x%p+p)%p,mn=x=>Number((x%pp+pp)%pp);
  if([h,g,a,E,C,P,Q,u+w,Y,roots[0]-roots[1],roots[1]-roots[2],roots[2]-roots[0]].some(z=>mn(z)===0))continue;
  const coeff=mn(ca),constant=mn(cb),inv=Array(p).fill(0);for(let a=1;a<p;a++)inv[a]=a===1?1:mod(-Math.floor(p/a)*inv[p%a]);
  const key=v=>v?`${v[0]}/${v[1]}`:'O';const plus=(s,t)=>{if(!s)return t;if(!t)return s;const [x,y]=s,[u,v]=t;
   if(x===u&&mod(y+v)===0)return null;const k=x===u?mod((3*x*x+coeff)*inv[mod(2*y)]):mod((v-y)*inv[mod(u-x)]);
   const a=mod(k*k-x-u);return[a,mod(k*(x-a)-y)];};
  const doubles=new Set(['O']);const sq=new Map();for(let y=0;y<p;y++){const k=y*y%p;if(!sq.has(k))sq.set(k,[]);sq.get(k).push(y)}
  for(let x=0;x<p;x++)for(const y of sq.get(mod(x*x*x+coeff*x+constant))||[])doubles.add(key(plus([x,y],[x,y])));
  const gs=free.map(v=>v.map(mn)),newMasks=[];for(const mask of todo){let s=null;for(let i=0;i<5;i++)if(mask&(1<<i))s=plus(s,gs[i]);if(!doubles.has(key(s)))newMasks.push(mask);}
  if(!newMasks.length)continue;
  let step=0,x=1,y=0;do {const xx=mod(x*mn(N)+y*mn(a*b)),yy=mod(x+y*mn(N));x=xx;y=yy;step++;if(step>p*p+1)throw Error('unit order')}while(x!==1||y!==0);
  evidence.push({prime:p,order:step,excluded_masks:newMasks});for(const mask of newMasks)todo.delete(mask);
  tm*=pp;period=lcm(period,2n*BigInt(step));period=lcm(period,pp);
 }
 if(todo.size)throw Error(`missing certificates ${Array.from(todo)}`);
 return {base_h:3,base_T:19,h_modulus:period.toString(),T_modulus:tm.toString(),certificates:evidence};
}

const direct=require('./resonant-square-height.json');
const bases=['current','next','small','half'];
const results=direct.models.map(({parameters})=>({parameters, runs:bases.map(basis=>{const r=jacobianWords(parameters,6,basis);return{basis,words:r.words,tests:r.tests,infinities:r.infinities,hits:r.hits,kummer:r.kummer};})}));
const all=results.flatMap(r=>r.runs);
const packet={radius:6, models:results.length, total_words:all.reduce((n,r)=>n+r.words,0), total_torsion_translates:all.reduce((n,r)=>n+r.tests,0),binary_words:31*results.length, infinite_progression:progressionCertificate(),per_model:results};
packet.per_model=results.map(({parameters,runs})=>({parameters,
  words_by_basis:runs.map(r=>r.words),torsion_tests_by_basis:runs.map(r=>r.tests),
  extra_points:runs.flatMap(r=>r.hits.map(hit=>({basis:r.basis,...hit}))),
  divisible_masks:runs[3].kummer.divisible_masks,infinity_masks:runs[3].kummer.infinity_masks}));
console.log(JSON.stringify(packet,null,2));
