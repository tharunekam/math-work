"use strict";
// All coefficients are ascending. Run with Node.js or any BigInt-capable JS engine.
function igcd(a,b) { a=a<0n?-a:a; b=b<0n?-b:b; while(b){const t=a%b;a=b;b=t}return a}
function rat(a,b=1n) { a=BigInt(a);b=BigInt(b);if(b===0n)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=igcd(a,b);return [a/g,b/g] }
const add=(x,y)=>rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>rat(x[0]*y[0],x[1]*y[1]),div=(x,y)=>rat(x[0]*y[1],x[1]*y[0]);
const eq=(x,y)=>x[0]===y[0]&&x[1]===y[1],txt=x=>String(x[0])+(x[1]===1n?"":"/"+x[1]),sq=x=>mul(x,x),qmul=(x,s)=>mul(x,rat(s)),zero=rat(0),one=rat(1);
function check(b,why){if(!b)throw Error(why)}
function polyMul(P,Q){const C=Array.from({length:P.length+Q.length-1},()=>zero);for(let i=0;i<P.length;i++)for(let j=0;j<Q.length;j++)C[i+j]=add(C[i+j],mul(P[i],Q[j]));return C}
function polyVal(P,x){let y=zero;for(let i=P.length-1;i>=0;i--)y=add(P[i],mul(y,x));return y}
function rqgcd(a,b){return rat(igcd(a[0]*b[1],b[0]*a[1]),a[1]*b[1])}
function sroot(x){if(x<0n)return null;if(x<=1n)return x;let r=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let s=(r+x/r)/2n;if(s>=r)break;r=s}return r*r===x?r:null}
function rss(x){const a=sroot(x[0]),b=sroot(x[1]);return a===null||b===null?null:rat(a,b)}
function signedCoefficients(xs,rho) {
  const offsets=xs.map(x=>sub(x,rho));
  const polynomial=offsets.reduce((p,x)=>polyMul(p,[neg(x),one]),[one]);
  const e=polynomial.slice().reverse().map((x,i)=>i%2?neg(x):x);
  const v=rss(e[6]);
  if(v===null || v[0]===0n) return [];
  return [v,neg(v)].map(V=>{
    const h=div(neg(e[5]),qmul(V,2));
    const H=add(sub(mul(e[1],V),sq(h)),e[4]);
    const K=sub(add(qmul(V,2),e[3]),mul(h,e[1]));
    const J=add(mul(h,H),mul(V,K));
    let cs=[K,add(H,mul(K,rho)),add(qmul(mul(rho,H),2),mul(K,sq(rho))),
            sub(add(qmul(mul(sq(rho),H),3),mul(K,mul(sq(rho),rho))),J)];
    let alternate=false;
    if(cs.every(x=>x[0]===0n)) {
      alternate=true;
      cs=[one,rho,sq(rho),sub(mul(sq(rho),rho),V)];
    }
    const scale=cs.reduce((d,x)=>d/igcd(d,x[1])*x[1],1n);
    const coeff=cs.map(x=>x[0]*(scale/x[1]));
    return {e,V,h,H,K,J,coeff,alternate};
  });
}
function smallestBound(coeff) {
  let d=3;while(d>0 && coeff[d]===0n)d--;
  if(d===0)return 0n;
  const sign=coeff[d]>0n?1n:-1n;
  const opp=coeff.map(x=>x*sign<0n?-x*sign:0n);
  const leading=sign*coeff[d];
  function possible(a) {
    if(d===3)return leading*a*a*a<=3n*opp[2]*a*a+3n*opp[1]*a+opp[0];
    if(d===2)return 3n*leading*a*a<=3n*opp[1]*a+opp[0];
    return 3n*leading*a<=opp[0];
  }
  let lo=0n,hi=1n;
  while(possible(hi)){lo=hi;hi*=2n}
  while(hi-lo>1n){const mid=(hi+lo)/2n;if(possible(mid))lo=mid;else hi=mid}
  return lo;
}
function normalizedModels(xs,rho,chart,a,root) {
  const {e,h,V}=chart, A=rat(a),z=neg(add(rho,div(one,A)));
  const a3=mul(sq(A),A);
  let possible=[];
  if(z[0]===0n) {
    possible=[div(sub(e[4],sq(h)),qmul(V,2))];
  } else {
    const base=add(add(mul(sq(z),z),mul(h,z)),V);
    const target=div(root,a3);
    possible=[target,neg(target)].map(t=>div(sub(t,base),sq(z)));
  }
  return possible.map(u=>{
    const g0=sub(add(sq(h),qmul(mul(u,V),2)),e[4]);
    const g1=add(add(qmul(V,2),qmul(mul(u,h),2)),e[3]);
    const g2=sub(add(sq(u),qmul(h,2)),e[2]);
    const g3=add(qmul(u,2),e[1]);
    const g=[g0,g1,g2,g3];
    const d=polyVal(g,neg(rho));
    if(d[0]<=0n || !rss(d))return {admissibleScale:false};
    const C=div(g3,d);
    const B=div(sub(g2,qmul(mul(rho,g3),3)),d);
    const slopeSum=div(add(sub(g1,qmul(mul(rho,g2),2)),qmul(mul(sq(rho),g3),3)),d);
    const model={admissibleScale:true,ABC:[slopeSum,B,C].map(txt)};
    if([slopeSum,B,C].some(c=>c[1]!==1n||c[0]<=0n))return model;
    if(C[0]%a)return model;
    const rest=slopeSum[0]-a,prod=C[0]/a;
    const w=sroot(rest*rest-4n*prod);if(w===null || (rest-w)%2n)return model;
    const b=(rest-w)/2n,c=rest-b;
    if(!(a<b&&b<c&&a*b+a*c+b*c===B[0]))return model;
    const ys=xs.map(x=>rss([a,b,c].reduce((r,v)=>mul(r,add(one,qmul(x,v))),one)));
    check(ys.every(Boolean),"false original ordinate");
    model.solution={abc:[a,b,c].map(String),xs:xs.map(txt),positiveYs:ys.map(txt),u:txt(u),V:txt(V),d:txt(d)};
    return model;
  });
}
function probeControl() {
  const xs=[rat(11),rat(1,2),rat(13,68),rat(7,2),rat(29,4),rat(808,17)];
  const rho=rat(139,44),a=1n;
  const root=rss(xs.reduce((r,x)=>mul(r,add(one,qmul(x,a))),one));
  check(root!==null,"control slope product");
  const branches=signedCoefficients(xs,rho);
  const models=branches.flatMap(br=>normalizedModels(xs,rho,br,a,root));
  const exact=models.find(m=>m.solution);
  check(exact&&exact.solution.abc.join()==="1,4,34","failed finite pole control");
  const br=branches.find(q=>txt(q.V)===exact.solution.V);
  check(smallestBound(br.coeff)>=1n,"incorrect slope cutoff");
  return {rho:txt(rho),points:xs.map(txt),lines:["42X−12","−90X+405"],...exact.solution};
}
function intElementary(xs) {
  const e=[1n,0n,0n,0n,0n,0n,0n];
  for(const x of xs) for(let i=6;i>0;i--)e[i]+=x*e[i-1];
  return e;
}
function integerPlane(offsets,V,r,s) {
  const e=intElementary(offsets), t=8n*V*V*V;
  const H=t*(e[1]*V+e[4])-2n*V*e[5]*e[5];
  const K=t*(2n*V+e[3])+4n*V*V*e[5]*e[1];
  const J=(-e[5]*H)/(2n*V)+V*K;
  const coeff=[s*s*s*K,s*s*(H+K*r),s*(2n*r*H+K*r*r),3n*r*r*H+K*r*r*r-J];
  if(coeff.every(c=>c===0n))return [s*s*s,s*s*r,s*r*r,r*r*r-V];
  return coeff;
}
function factorMask(num, primeIndices) {
  let x=Math.abs(num), mask=num<0?1n:0n;
  for(let p=2;p<=x;p++) {
    if(x%p)continue;
    if(!primeIndices.has(p))primeIndices.set(p,primeIndices.size+1);
    while(x%p===0){x/=p;mask^=1n<<BigInt(primeIndices.get(p))}
  }
  return mask;
}
function contactGenerator(xs) {
  const poles=new Map(),sum=(v,j)=>v.reduce((r,x)=>r+x,0);
  function addPole(v,source) {
    if(v[0]===0n || xs.some(x=>v[0]===BigInt(x)*v[1]))return;
    const key=txt(v);
    if(!poles.has(key))poles.set(key,{v,sources:new Set()});
    poles.get(key).sources.add(source);
  }
  function roots(A,B,C,source) {
    if(A===0n){if(B!==0n)addPole(rat(-C,B),source);return}
    const d=sroot(B*B-4n*A*C);
    if(d===null)return;
    addPole(rat(-B+d,2n*A),source);if(d!==0n)addPole(rat(-B-d,2n*A),source);
  }
  for(let i=1;i<5;i++)for(let j=i+1;j<6;j++) {
    const L=[xs[0],xs[i],xs[j]],R=xs.filter((_,k)=>k!==0&&k!==i&&k!==j);
    const p=v=>v[0]*v[1]+v[0]*v[2]+v[1]*v[2],m=v=>v[0]*v[1]*v[2];
    roots(BigInt(sum(R)-sum(L)),BigInt(p(L)-p(R)),BigInt(m(R)-m(L)),"partition");
  }
  const e=intElementary(xs.map(BigInt)),U=-e[1],K=4n*e[2]-e[1]*e[1],q=8n*e[3]+U*K;
  roots(4n*K*K-16n*U*q-256n*e[4], -4n*K*q+256n*e[5],q*q-256n*e[6],"infinity");
  return Array.from(poles.values());
}
function generatorScan(max,budget=200000,minGreatest=6) {
  check(21*max**4<Number.MAX_SAFE_INTEGER,"integer partition coefficients exceed safe range");
  const out={minimumLargestMark:minGreatest,maximumMark:max,sextets:0,distinctContacts:0,
   partitionContacts:0,infinityContacts:0,bothGenerators:0,positiveCaps:0,largestCap:"0",
   slopeCandidates:0,squareSlopeProducts:0,branches:0,positiveSquareScales:0,oversize:[],solutions:[]};
  function row(xs) {
    out.sextets++;
    for(const {v:rho,sources} of contactGenerator(xs)) {
      out.distinctContacts++;
      if(sources.has("partition"))out.partitionContacts++;
      if(sources.has("infinity"))out.infinityContacts++;
      if(sources.size===2)out.bothGenerators++;
      const [r,s]=rho,off=xs.map(n=>s*BigInt(n)-r);
      const absV=sroot(off.reduce((a,b)=>a*b,1n));
      check(absV!==null&&absV>0n,"generated contact fails exact square");
      for(const sign of [-1n,1n]) {
        const cap=smallestBound(integerPlane(off,sign*absV,r,s));
        if(cap===0n)continue;
        out.positiveCaps++;
        if(cap>BigInt(out.largestCap))out.largestCap=String(cap);
        if(cap>BigInt(budget)){out.oversize.push({xs,rho:txt(rho),sign:Number(sign),cap:String(cap)});continue}
        out.slopeCandidates+=Number(cap);
        for(let a=1n;a<=cap;a++) {
          const w=sroot(xs.reduce((v,x)=>v*(1n+a*BigInt(x)),1n));
          if(w===null)continue;
          out.squareSlopeProducts++;
          const marks=xs.map(x=>rat(x)),br=signedCoefficients(marks,rho).find(z=>(z.V[0]<0n?-1n:1n)===sign);
          check(smallestBound(br.coeff)===cap,"rational and scaled plane disagree");
          for(const model of normalizedModels(marks,rho,br,a,rat(w))) {
            out.branches++;if(model.admissibleScale)out.positiveSquareScales++;
            if(model.solution)out.solutions.push(model.solution);
          }
        }
      }
    }
  }
  function recur(xs,start) {
    if(xs.length===6){if(xs[5]>=minGreatest)row(xs);return}
    for(let n=start;n<=max-(5-xs.length);n++)recur([...xs,n],n+1)
  }
  recur([],1);return out;
}
if(typeof module!=="undefined"&&require.main===module)
  console.log(JSON.stringify(generatorScan(...process.argv.slice(2).map(Number)),null,2));
