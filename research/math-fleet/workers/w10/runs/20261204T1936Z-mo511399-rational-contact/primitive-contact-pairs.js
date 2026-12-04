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
const divCache=new Map();
function divisors(n) {
  if(divCache.has(n))return divCache.get(n);
  const out=[];for(let k=1;k*k<=n;k++)if(n%k===0){out.push(k);if(k*k!==n)out.push(n/k)}
  divCache.set(n,out);return out;
}
function gcdNumber(a,b){while(b)[a,b]=[b,a%b];return Math.abs(a)}

const smallHeightCache=new Map();
function smallHeightRows(W) {
  if(smallHeightCache.has(W))return smallHeightCache.get(W);
  const ps=new Map(),table=[];
  for(let s=1;s<=4;s++)for(let r=-2*s*W;r<=3*s*W;r++) {
    if(gcdNumber(Math.abs(r),s)!==1)continue;
    const masks=[];for(let x=0;x<=W;x++){const v=s*x-r;masks.push(v===0?null:factorMask(v,ps))}
    table.push({r,s,masks});
  }
  smallHeightCache.set(W,table);return table;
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
  const W=xs[xs.length-1];
  check(xs[0]===0&&W<=100,"weighted root arithmetic domain");
  for(let i=1;i<5;i++)for(let j=i+1;j<6;j++) {
    const L=[xs[0],xs[i],xs[j]], R=xs.filter((_,k)=>k!==0&&k!==i&&k!==j);
    const su=v=>v[0]+v[1]+v[2],pa=v=>v[0]*v[1]+v[0]*v[2]+v[1]*v[2],pr=v=>v[0]*v[1]*v[2];
    for(const [n,d] of [[2,1],[1,2],[3,1],[1,3]]) {
      const A=n*n-d*d,B=-n*n*su(L)+d*d*su(R),C=n*n*pa(L)-d*d*pa(R),D=d*d*pr(R);
      for(const v of divisors(Math.abs(A)))for(const m of divisors(D)) {
        if(m>4*W*v||gcdNumber(m,v)!==1)continue;
        for(const u of [-m,m]) {
          const z=((A*u+B*v)*u+C*v*v)*u+D*v*v*v;
          check(Number.isSafeInteger(z),"unbounded root evaluation");
          if(z===0)addPole(rat(u,v),"weighted");
        }
      }
    }
  }
  for(const {r,s,masks} of smallHeightRows(W)) {
    let p=0n,ok=true;
    for(const x of xs){if(masks[x]===null){ok=false;break}p^=masks[x]}
    if(ok && p===0n)addPole(rat(r,s),"smallHeight");
  }
  const initial=Array.from(poles.values());
  for(const item of initial) {
    const [r,s]=item.v;
    for(let i=1;i<5;i++)for(let j=i+1;j<6;j++) {
      const L=[xs[0],xs[i],xs[j]].map(BigInt),R=xs.filter((_,k)=>k!==0&&k!==i&&k!==j).map(BigInt);
      const at=v=>v.reduce((z,x)=>z*(r-s*x),1n);
      const su=v=>v[0]+v[1]+v[2],pa=v=>v[0]*v[1]+v[0]*v[2]+v[1]*v[2],pr=v=>v[0]*v[1]*v[2];
      const p=at(L),q=at(R),c3=q-p,c2=-q*su(L)+p*su(R),c1=q*pa(L)-p*pa(R),c0=-q*pr(L)+p*pr(R);
      check(((c3*r+c2*s)*r+c1*s*s)*r+c0*s*s*s===0n,"known root of successor pencil");
      roots(c3*s*s,(c2*s+c3*r)*s,c1*s*s+c2*r*s+c3*r*r,"successor");
    }
  }
  return Array.from(poles.values());
}
function cmp(a,b){const d=a[0]*b[1]-b[0]*a[1];return d<0n?-1:d>0n?1:0}
function rebase(marks,roots,limit) {
  if(marks.some(x=>roots.some(y=>eq(x,y))))return {atBranch:true,charts:[],solutions:[]};
  const charts=[],solutions=[];
  for(const pole of [null,...roots]) {
    const transform=x=>div(one,sub(x,pole)), X=pole?marks.map(transform):marks, R=pole?[zero,...roots.filter(x=>!eq(x,pole)).map(transform)]:roots;
    for(const sign of [-1,1]) {
      const xx=X.map(x=>qmul(x,sign)).sort(cmp),rr=R.map(x=>qmul(x,sign)).sort(cmp);
      if(cmp(xx[0],rr[2])<=0)continue;
      const spacing=xx.slice(1).reduce((v,x)=>rqgcd(v,sub(x,xx[0])),zero);
      const box=div(spacing,sub(rr[2],rr[0])),K=(box[0]-1n)/box[1];
      charts.push({pole:pole?txt(pole):"infinity",sign,cap:String(K),skipped:K>BigInt(limit)});
      if(K>BigInt(limit))continue;
      const marksOnGrid=xx.map(x=>div(sub(x,xx[0]),spacing));
      check(marksOnGrid.every(x=>x[1]===1n),"mark grid");
      const distances=rr.map(x=>div(sub(xx[0],x),spacing));
      for(let k=1n;k<=K;k++){
        const d=qmul(distances[2],k),n=(d[0]-1n)/d[1];if(n<=0n)continue;
        const ds=distances.map(x=>sub(qmul(x,k),rat(n)));
        if(ds.some(x=>x[0]<=0n||x[1]%x[0]!==0n))continue;
        const abc=ds.map(x=>x[1]/x[0]).sort((a,b)=>a<b?-1:a>b?1:0);
        if(abc[0]===abc[1]||abc[1]===abc[2])continue;
        const inputs=marksOnGrid.map(x=>k*x[0]+n),ys=inputs.map(x=>sroot(abc.reduce((r,a)=>r*(1n+a*x),1n)));
        if(ys.every(y=>y!==null))solutions.push({abc:abc.map(String),inputs:inputs.map(String),ys:ys.map(String),k:String(k),n:String(n),pole:pole?txt(pole):"infinity",sign});
      }
    }
  }
  return {charts,solutions};
}
function finiteContacts(xs) {
  const rows=contactGenerator(xs);
  return rows.map(item=>{
    const [r,s]=item.v,off=xs.map(x=>s*BigInt(x)-r);
    const w=sroot(off.reduce((l,n)=>l*n,1n));check(w!==null&&w>0n,"contact square");
    return {...item,e:intElementary(off),w};
  });
}
function rawPair(rho,sigma,signV,signW) {
  const [r,s]=rho.v,[t,v]=sigma.v,V=signV*rho.w,e=rho.e,n=s*t-r*v;
  let uv;
  if(n===0n) {
    uv=rat(4n*V*V*e[4]-e[5]*e[5],8n*V*V*V);
  } else {
    const w=signW*s*s*s*sigma.w;
    uv=rat(2n*V*(w-n*n*n-V*v*v*v)+e[5]*n*v*v, 2n*V*n*n*v);
  }
  const [k,l]=uv;
  const c3=2n*V*l*(2n*k+e[1]*l);
  if(c3===0n)return null;
  const c2=2n*V*k*k-2n*e[5]*l*l-2n*V*e[2]*l*l;
  const c1=2n*V*(2n*V+e[3])*l*l-2n*e[5]*k*l;
  const d2=c3*v*v,d1=(c2*v+c3*n)*v,d0=c1*v*v+c2*n*v+c3*n*n;
  const root=sroot(d1*d1-4n*d2*d0);
  if(root===null||root===0n)return null;
  const zs=[rat(n,v),rat(-d1-root,2n*d2),rat(-d1+root,2n*d2)];
  if(eq(zs[0],zs[1])||eq(zs[0],zs[2]))return null;
  // Check every recovered root in the original rational polynomial, independently of synthetic division.
  const h=rat(-e[5],2n*V),u=uv;
  const coeff=[sub(add(sq(h),qmul(mul(u,rat(V)),2)),rat(e[4])),add(add(rat(2n*V),qmul(mul(u,h),2)),rat(e[3])),sub(add(sq(u),qmul(h,2)),rat(e[2])),add(qmul(u,2),rat(e[1]))];
  check(zs.every(z=>polyVal(coeff,z)[0]===0n),"reconstructed root");
  return zs.map(z=>div(add(z,rat(r)),rat(s))).sort(cmp);
}
function pairCensus(max,minLast=6,chartCap=250000,saveAll=false) {
  const counts={max,minLast,chartCap,markSets:0,contacts:0,weighted:0,smallHeight:0,successorOnly:0,orderedPairs:0,branches:0,splitOccurrences:0,distinctRawModels:0,branchMarks:0,positiveDilationCharts:0,integerDilations:0,skipped:[],solutions:[],examples:[]};
  function row(xs) {
    if(xs.reduce(gcdNumber,0)!==1)return;
    const reversed=xs.map((x,i)=>xs[5]-xs[5-i]);
    for(let i=0;i<6;i++){if(xs[i]>reversed[i])return;if(xs[i]<reversed[i])break}
    counts.markSets++;
    const points=finiteContacts(xs);counts.contacts+=points.length;counts.smallHeight+=points.filter(p=>p.sources.has("smallHeight")).length;counts.weighted+=points.filter(p=>p.sources.has('weighted')).length;counts.successorOnly+=points.filter(p=>p.sources.size===1&&p.sources.has("successor")).length;
    const models=new Map();
    for(const first of points)for(const second of points){
      counts.orderedPairs++;
      for(const vSign of [-1n,1n])for(const ySign of (first===second?[1n]:[-1n,1n])){
        counts.branches++;
        const roots=rawPair(first,second,vSign,ySign);if(!roots)continue;
        counts.splitOccurrences++;
        const key=roots.map(txt).join(",");
        if(!models.has(key))models.set(key,{roots,first:txt(first.v),second:txt(second.v),vSign:String(vSign),ySign:String(ySign)});
      }
    }
    for(const seed of models.values()) {
      counts.distinctRawModels++;
      const norm=rebase(xs.map(x=>rat(x)),seed.roots,chartCap);
      if(norm.atBranch)counts.branchMarks++;
      const good=norm.charts.filter(q=>Number(q.cap)>0);
      counts.positiveDilationCharts+=good.length;
      for(const chart of good){if(chart.skipped)counts.skipped.push({xs,roots:seed.roots.map(txt),chart});else counts.integerDilations+=Number(chart.cap)}
      for(const solution of norm.solutions)counts.solutions.push({...solution,seedMarks:xs,seedRoots:seed.roots.map(txt)});
      if(saveAll||(good.length&&counts.examples.length<24))counts.examples.push({xs,roots:seed.roots.map(txt),first:seed.first,second:seed.second,vSign:seed.vSign,ySign:seed.ySign,charts:norm.charts});
    }
  }
  function build(xs,start) {if(xs.length===6){if(xs[5]>=minLast)row(xs);return}for(let n=start;n<=max-(5-xs.length);n++)build([...xs,n],n+1)}
  build([0],1);return counts;
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(pairCensus(...process.argv.slice(2).map(Number)),null,2));
