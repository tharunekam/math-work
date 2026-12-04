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
function census(max,r,s=1,rowLimit=200000,keepModels=false) {
  const R=BigInt(r),S=BigInt(s),rho=rat(R,S);
  check(rho[0]===R&&rho[1]===S&&s>0,"primitive pole required");
  const values=[], primes=new Map(), masks=[];
  for(let n=1;n<=max;n++) {
    const u=s*n-r;
    if(!u)continue;
    values.push(n);
    masks.push(factorMask(u,primes));
  }
  const answer={max,contact:txt(rho),squareContactSextets:0,contactSignsWithPositiveCutoff:0,
    testedSmallestSlopes:0,allSlopeProductsSquares:0,normalizedBranches:0,positiveSquareScales:0,
    maximumMinSlope:0,oversize:[],solutions:[]};
  const triples=new Map();
  function visit(row) {
    answer.squareContactSextets++;
    const offsets=row.map(x=>S*BigInt(x)-R);
    const absV=sroot(offsets.reduce((l,x)=>l*x,1n));
    check(absV!==null&&absV!==0n,"square-class join");
    for(const sign of [-1n,1n]) {
      const v=sign*absV, plane=integerPlane(offsets,v,R,S),cap=smallestBound(plane);
      if(!cap) continue;
      answer.contactSignsWithPositiveCutoff++;
      check(cap<=BigInt(Number.MAX_SAFE_INTEGER),"bound exceeds exact integer range");
      answer.maximumMinSlope=Math.max(answer.maximumMinSlope,Number(cap));
      if(cap>BigInt(rowLimit)){answer.oversize.push({row,sign:Number(sign),cap:String(cap)});continue}
      answer.testedSmallestSlopes+=Number(cap);
      for(let a=1n;a<=cap;a++) {
        const w=sroot(row.reduce((m,x)=>m*(1n+a*BigInt(x)),1n));
        if(w===null)continue;
        answer.allSlopeProductsSquares++;
        const xs=row.map(x=>rat(x)), br=signedCoefficients(xs,rho).find(q=>(q.V[0]<0n?-1n:1n)===sign);
        check(br&&smallestBound(br.coeff)===cap,"independent rational plane");
        for(const model of normalizedModels(xs,rho,br,a,rat(w))) {
          answer.normalizedBranches++;
          if(model.admissibleScale)answer.positiveSquareScales++;
          if(model.solution)answer.solutions.push(model.solution);
        }
      }
    }
  }
  for(let l=3;l<values.length-2;l++) {
    const k=l-1;
    for(let i=0;i<k;i++)for(let j=i+1;j<k;j++) {
      const mask=masks[i]^masks[j]^masks[k];
      const bucket=triples.get(mask);
      if(bucket)bucket.push([i,j,k]);else triples.set(mask,[[i,j,k]]);
    }
    for(let m=l+1;m<values.length;m++)for(let n=m+1;n<values.length;n++) {
      const match=triples.get(masks[l]^masks[m]^masks[n]);
      if(!match)continue;
      for(let [i,j,k] of match)visit([values[i],values[j],values[k],values[l],values[m],values[n]]);
    }
  }
  return answer;
}
if(typeof module!=="undefined"&&require.main===module)
  console.log(JSON.stringify(census(...process.argv.slice(2).map(Number)),null,2));
