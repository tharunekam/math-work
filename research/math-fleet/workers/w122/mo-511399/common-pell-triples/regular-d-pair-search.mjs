function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }
const sqrt=isqrt;
function dpAdjacent(t0){
 const t=BigInt(t0),a=t-1n,b=4n*t,c=t*(4n*t+1n)**2n-1n;
 const g=gcd(a,b),abc=[a/g,b/g,c/g],us=[t+1n,4n*t*(4n*t*t-1n)],marks=new Set(us.map(v=>v*g));
 if(square(4n*t+1n))marks.add(g);
 if(5n*g%(t-1n)===0n)marks.add(g*(4n*t+6n)+5n*g/(t-1n));
 const x=(t-1n)*(t*t-t-1n);
 if(x>0n&&square((1n+a*x)*(1n+b*x)*(1n+c*x)))marks.add(g*x);
 for(const z of marks)if(!square(abc.reduce((m,A)=>m*(1n+A*z),1n)))throw Error('positive control');
 return {t:t0,abc:abc.map(String),marks:[...marks].map(String)};
}
function crossQuadruples(aBound,uBound,radius){
 const models=new Map(),dupes=new Set();let pairs=0,quadruples=0,occurrences=0;
 for(let d=1;d<=aBound;d++)for(let r=2;r*r<=d*uBound+1;r++){
  const a=BigInt(d),rr=BigInt(r);
  if((r*r-1)%d)continue;const n=(r*r-1)/d;if(n<=d)continue;const u=BigInt(n);pairs++;
  for(const sign of [-1n,1n]){
   const R=rr*sign,B=a+u+2n*R,V=4n*R*(a+R)*(u+R);
   if(B<=0n||V<=0n)continue;
   const Q=[a,u,B,V].sort((x,y)=>x<y?-1:x>y?1:0);
   if(new Set(Q).size!==4)continue;
   const qkey=Q.join(',');if(dupes.has(qkey))continue;dupes.add(qkey);quadruples++;
   for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
    const U=Q[i],Y=Q[j],w=isqrt(U*Y+1n);
    if(w*w!==U*Y+1n)throw Error("D quadruple");
    const [D,E]=Q.filter((_,k)=>k!==i&&k!==j);
    for(const orientation of [-1n,1n]){
     let prev=0n,c=U+Y+orientation*2n*w;
     for(let k=1;k<=radius;k++){
      if(c>0n&&c!==D&&c!==E){
       const g=gcd(gcd(D,E),c),abc=[D/g,E/g,c/g].sort((x,y)=>x<y?-1:x>y?1:0);
       const key=abc.join(',');let row=models.get(key);
       if(!row){row={abc:abc.map(String),marks:new Set(),source:[...Q.map(String),i,j,Number(orientation),k]};models.set(key,row)}
       row.marks.add(String(g*U));row.marks.add(String(g*Y));occurrences++;
      }
      [prev,c]=[c,(4n*w*w-2n)*c-prev+2n*(U+Y)];
     }
    }
   }
  }
 }
 for(const obj of models.values()){
  const [a,b,c]=obj.abc.map(BigInt),R=c-a-b;if(R>0n&&R%(a*b)===0n)obj.marks.add(String(R/(a*b)));
  obj.marks=[...obj.marks];
 }
 return {aBound,uBound,radius,pairs,quadruples,occurrences,rows:[...models.values()]};
}function allRegularDP(first,last) {
 const keep=new Map();let divisors=0,pairs=0,admissible=0,regular=0,marked5=0;
 function factors(x,out,expo=1){for(let p=2;p*p<=x;p+=p===2?1:2){let e=0;while(x%p===0){x/=p;e++}if(e)out.set(p,(out.get(p)||0)+expo*e)}if(x>1)out.set(x,(out.get(x)||0)+expo)}
 for(let n=first;n<=last;n++)for(const eps of [-1,1]){
   const A=BigInt(n),E=BigInt(eps),ps=new Map([[2,1]]);factors(n,ps,2);factors(Math.abs(2*eps*n-3),ps);
   const ds=[1];for(const [p,e] of ps){let init=ds.slice(),pk=1;for(let j=1;j<=e;j++){pk*=p;for(const d of init)ds.push(d*pk)}}
   for(const D of ds)for(const orientation of [-1,1]){
    const l=D*orientation;divisors++;
    if(!Number.isSafeInteger(l))throw Error('unsafe divisor');
    const r0=l-n+eps;
    if(r0===0||Math.abs(r0)===1||(r0%n)*(r0%n)%n!==1%n)continue;
    const r=BigInt(r0),U=(r*r-1n)/A;
    if(U===A)continue;pairs++;
    const B=A+U+2n*r,V=4n*r*(A+r)*(U+r);
    if(B<=0n||V<=0n||new Set([A,U,B,V]).size!==4)continue;
    const w=2n*r*(r+U)-1n,C=U+V+2n*E*w;
    if(C<=A||C<=B||A===B)continue;admissible++;
    const g=gcd(gcd(A,B),C),num=2n*g*w,L=BigInt(l);
    if(num%L)continue;
    const R=num/L,x1=U*g,x2=V*g;if(R<=0n||R===x1||R===x2)continue;
    const abc=[A/g,B/g,C/g].sort((p,z)=>p<z?-1:p>z?1:0),marks=[x1,x2,R],key=abc.join(',');
    if((C-A-B)*g!==R*A*B||w*w!==1n+U*V)throw Error("regular certificate");
    for(const x of marks)if(!square(abc.reduce((s,b)=>s*(1n+b*x),1n)))throw Error('bad source mark');
    let old=keep.get(key);if(!old){old={abc:abc.map(String),marks:new Set(),src:[n,String(U),String(r),eps]};keep.set(key,old)}
    for(const x of marks)old.marks.add(String(x));regular++;
   }
 }
 for(const x of keep.values())x.marks=[...x.marks];
 return {first,last,divisors,pairs,admissible,regular,rows:[...keep.values()]};
}function rationalExceptional(n){
 const r=BigInt(n);if(r%3n!==2n||r<2n)throw Error("parameter");
 const U=2n*(r*r-1n)/3n,B=3n+2n*U+4n*r;
 const V=2n*r*(2n*r+3n)*(U+r),w=2n*r*(r+U)-1n,C=2n*(U+V+2n*w);
 const g=gcd(gcd(3n,B),C),abc=[3n/g,B/g,C/g],marks=[g*U/2n,g*V/2n,g*2n*(2n*r*r+2n*r-3n)/3n];
 if(new Set(marks).size!==3||abc[0]>=abc[1]||abc[1]>=abc[2])throw Error('degenerate');
 for(const x of marks)if(!square(abc.reduce((p,c)=>p*(1n+c*x),1n)))throw Error("control");
 return {r:n,abc:abc.map(String),marks:marks.map(String)};
}function fourSlope(z0){
 const z=BigInt(z0),u=(8n*z*z-26n)/27n;
 if(z<1n||(z%81n!==19n&&z%81n!==62n)||24n>u+14n||u%24n!==10n)throw Error("bad z");
 const a=(3n*u+2n)/8n,b=(2n*u+1n)/3n,R=96n*u+8n,c=a+b+a*b*R;
 const v=4n*(3n*u+1n)*(12n*u+7n)*(4n*u+1n),x1=24n*u,x2=24n*v,x3=9n;
 if(1n+9n*a!==z*z||1n+9n*b!==16n*a||1n+9n*c!==a*(24n*u+7n)**2n)throw Error("fourth");
 const marks=[x1,x2,R,x3].sort((x,y)=>x<y?-1:1);
 if(new Set(marks).size!==4||gcd(gcd(a,b),c)!==1n||!(a<b&&b<c))throw Error("chart");
 for(const x of marks){if(!square((1n+a*x)*(1n+b*x)*(1n+c*x)))throw Error("exact marks")}
 return {z:z0,abc:[a,b,c].map(String),marks:marks.map(String)};
}function periodic(cap,rows){
  const pp=[17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163];
  const table=pp.map(p=>{
    const qr=new Uint8Array(p);for(let i=0;i<p;i++)qr[i*i%p]=1;
    return Array.from({length:p},(_,a)=>{
      const d=new Int32Array(p),z=new Int32Array(p);let v=1;
      for(let b=0;b<p;b++)for(let j=0;j<32;j++){
        v+=a;if(v>=p)v-=p;
        if(v===0)z[b]|=1<<j;else if(!qr[v])d[b]|=1<<j;
      }return [d,z];
    });
  });
  const result=[];let survivors=0;
  for(const row of rows){
    const [a,b,c]=row.abc.map(BigInt),known=new Set(row.marks.map(String));
    const masks=pp.map((p,i)=>{
      const t=table[i],A=t[Number(a%BigInt(p))],B=t[Number(b%BigInt(p))],C=t[Number(c%BigInt(p))];
      const arr=new Int32Array(p);for(let w=0;w<p;w++)arr[w]=~(A[0][w]^B[0][w]^C[0][w])|A[1][w]|B[1][w]|C[1][w];
      return arr;
    });
    const found=[];for(let block=0;block<Math.ceil(cap/32);block++){
      let mask=-1;for(let i=0;mask&&i<pp.length;i++)mask&=masks[i][block%pp[i]];
      while(mask){const bit=mask&-mask;mask^=bit;const xnum=1+block*32+31-Math.clz32(bit);if(xnum>cap)continue;
        const x=BigInt(xnum);survivors++;
        if(square((1n+a*x)*(1n+b*x)*(1n+c*x)))found.push(String(x));
      }
    }
    for(const m of known)if(BigInt(m)<=BigInt(cap)&&!found.includes(m))throw Error("positive control missing");
    result.push({abc:row.abc,known:[...known],within:found,extra:found.filter(x=>!known.has(x))});
  }
  return {cap,curves:rows.length,positions:cap*rows.length,survivors,result};
}function growIntegralMarks(abc,initial,maximumRounds=5) {
  const [a,b,c]=abc,S1=a+b+c,S2=a*b+a*c+b*c,S3=a*b*c;
  const points=new Map,added=[],tangents=new Set,chords=new Set;
  function record(x,source) {
    if(x<0n||points.has(x))return;
    const n=(1n+a*x)*(1n+b*x)*(1n+c*x),y=sqrt(n);
    if(y*y!==n)throw Error('Invalid group candidate');
    points.set(x,y);if(source)added.push({x:String(x),y:String(y),source});
  }
  record(0n);for(const value of initial)record(BigInt(value));
  function projected(n,d,source) {
    if(!d)return;
    if(n%d===0n)record(n/d,source);
    for(let i=0;i<3;i++) {
      const h=abc[i],j=abc[(i+1)%3],k=abc[(i+2)%3];
      const m=(h-j-k)*d-j*k*n,q=j*k*(h*n+d);
      if(q&&m%q===0n)record(m/q,[...source,'torsion',i]);
    }
  }
  let round=0;
  for(;round<maximumRounds;round++) {
    const old=[...points];
    for(let i=0;i<old.length;i++){
      const [x,y]=old[i];
      if(!tangents.has(x)){
        tangents.add(x);projected(x,1n,['point',String(x)]);
        const m=3n*S3*x*x+2n*S2*x+S1,d=(2n*y)**2n;
        projected(m*m-(S2+2n*S3*x)*d,S3*d,['double',String(x)]);
      }
      for(let j=i+1;j<old.length;j++){
        const [z,w]=old[j],key=[x,z].join(',');
        if(chords.has(key))continue;
        chords.add(key);const d=(z-x)**2n;
        for(const sign of [-1n,1n]){
          const m=w+sign*y;projected(m*m-(S2+S3*(x+z))*d,S3*d,['chord',String(x),String(z),String(sign)]);
        }
      }
    }
    if(old.length===points.size)break;
  }
  return {stabilized:round<maximumRounds,round,added,marks:[...points.keys()].filter(x=>x>0n).sort((a,b)=>a<b?-1:1).map(String)};
}
function inspectHalves(abc,marks) {
  const [a,b,c]=abc,roots=[a*b,a*c,b*c],S2=roots[0]+roots[1]+roots[2],S3=a*b*c;
  const xs=[0n,...new Set(marks.map(BigInt))],ys=xs.map(x=>sqrt((1n+a*x)*(1n+b*x)*(1n+c*x)));
  const known=new Set(xs),extra=new Map;
  let chords=0,divisible=0,halfCoordinates=0,translatedCoordinates=0;
  function inspect(n,d) {
    if(n<=0n||n%d)return;
    const x=n/d;if(known.has(x)||extra.has(x))return;
    const z=(1n+a*x)*(1n+b*x)*(1n+c*x),y=sqrt(z);
    if(y*y!==z)throw Error('Invalid translated half');
    extra.set(x,[String(x),String(y)]);
  }
  for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++){
    const x=xs[i],z=xs[j],delta=x-z,q=delta<0n?-delta:delta,D=q*q;
    if(!D)continue;
    for(const sign of [-1n,1n]){
      chords++;const slope=ys[j]+sign*ys[i],N=slope*slope-(S2+S3*(x+z))*D,R=[];
      for(const root of roots){
        const h=N+root*D;if(h<0n)break;
        const s=sqrt(h);if(s*s!==h)break;R.push(s);
      }
      if(R.length!==3)continue;
      divisible++;const [p,r,s]=R;
      for(const h of [-1n,1n])for(const k of [-1n,1n]){
        halfCoordinates++;
        const t=h*r,w=k*s,K=N+p*t+p*w+t*w,Y=(p+t)*(p+w)*(t+w);
        inspect(K,D*S3);
        for(let l=0;l<xs.length;l++){
          const Xp=S3*xs[l],d=Xp*D-K;if(!d)continue;
          const d2=d*d,offset=((S2+Xp)*D+K)*d2,den=S3*D*d2;
          for(const eps of [-1n,1n]){
            translatedCoordinates++;const rise=S3*ys[l]*q*D+eps*Y;inspect(rise*rise-offset,den);
          }
        }
      }
    }
  }
  return {chords,divisible,halfCoordinates,translatedCoordinates,extra:[...extra.values()]};
}
function catalogs(){
 const adj=Array.from({length:1999},(_,i)=>dpAdjacent(i+2));
 const defect=[];for(let r=2;r<=20000;r+=3)defect.push(rationalExceptional(r));
 const slope=[];for(let n=0;n<5000;n++)for(const residue of [19,62])slope.push(fourSlope(81*n+residue));
 const regular=allRegularDP(1,20000),quad=crossQuadruples(48,8000,2);
 return {adj,defect,slope,regular,quad};
}
function score(rows,cap){
 const r=periodic(cap,rows),extra=[],three=[];
 let survivors=r.survivors;
 for(let i=0;i<r.result.length;i++){const x=r.result[i],marks=[...new Set([...x.known,...x.extra])];
  if(marks.length>=3)three.push({abc:x.abc,marks});
  if(marks.length>=4&&(x.extra.length||x.known.length>=4))extra.push({abc:x.abc,marks});
 }
 return {curves:rows.length,cap,positions:r.positions,survivors,three,four:extra};
}
function summary(c){
 const rs=c.regular,qs=c.quad,s0=score(c.adj,2**18),s1=score(c.defect,2**18),s2=score(c.slope,2**18),s3=score(rs.rows,2**19),s4=score(qs.rows,16384);
 function pack(s){return {curves:s.curves,cap:s.cap,positions:s.positions,survivors:s.survivors,atLeastThree:s.three.length,atLeastFour:s.four.length,five:s.four.filter(r=>r.marks.length>=5),extraFour:s.four.filter(r=>r.marks.length===4)}}
 const fast=s=>({curves:s.curves,cap:s.cap,positions:s.positions,survivors:s.survivors,atLeastThree:s.three.length,atLeastFour:s.four.length,five:s.four.filter(r=>r.marks.length>=5)});
 return {divisorSource:{first:rs.first,last:rs.last,divisors:rs.divisors,pairs:rs.pairs,admissible:rs.admissible,regular:rs.regular,unique:rs.rows.length},quadrupleSource:{firstCoefficientBound:qs.aBound,secondCoefficientBound:qs.uBound,radius:qs.radius,pairs:qs.pairs,quadruples:qs.quadruples,occurrences:qs.occurrences,unique:qs.rows.length},adjacent:pack(s0),rationalException:fast(s1),fourFamily:fast(s2),integerDivisor:pack(s3),crossQuadruples:pack(s4)};
}
function groups(c){
 const ans={};for(const [tag,rows] of [['slope',c.slope],['exception',c.defect],['divisor',c.regular.rows]]){
  const out={rows:0,chords:0,divisible:0,halfCoordinates:0,translatedCoordinates:0,extra:[]};
  for(const r of rows){const abc=r.abc.map(BigInt),g=growIntegralMarks(abc,r.marks),q=inspectHalves(abc,g.marks);out.rows++;
   for(const k of ['chords','divisible','halfCoordinates','translatedCoordinates'])out[k]+=q[k];
   if(g.added.length||q.extra.length)out.extra.push({abc:r.abc,known:r.marks,added:g.added,extra:q.extra});
  }
  ans[tag]=out;
 }
 return ans;
}
const c=catalogs();
console.log(JSON.stringify(process.argv[2]==="groups"?groups(c):summary(c),null,2));
