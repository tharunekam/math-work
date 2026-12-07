"use strict";

const D=721n, E=35929n, F=E-D, N=D*E*F, bCurve=-432n*N*N;
const M0=[342n,5208n,N];
const sourceM=[342n,618n,5208n,9150n,11742n,12696n,15000n,15246n];
const basisIndices=[0,2,1,4,5,6];
const mod=(a,m)=>(a%m+m)%m;
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function iroot(x,k){
  if(x<0n)throw Error("negative root");
  if(x<2n)return x;
  const K=BigInt(k);
  let r=1n<<BigInt(Math.ceil(x.toString(2).length/k));
  while(true){const t=((K-1n)*r+x/(r**(K-1n)))/K;if(t>=r)return r;r=t;}
}
function frac(n,d=1n){if(d===0n)throw Error("zero denominator");const c=gcd(n,d)*(d<0n?-1n:1n);return [n/c,d/c];}
const fadd=(p,q)=>frac(p[0]*q[1]+p[1]*q[0],p[1]*q[1]);
const fsub=(p,q)=>frac(p[0]*q[1]-p[1]*q[0],p[1]*q[1]);
const fmul=(p,q)=>frac(p[0]*q[0],p[1]*q[1]);
const fdiv=(p,q)=>frac(p[0]*q[1],p[1]*q[0]);
const fcube=p=>[p[0]**3n,p[1]**3n];
const ftext=p=>p[1]===1n?String(p[0]):String(p[0])+"/"+String(p[1]);
function rationalCube(q){
  const n=q[0]<0n?-q[0]:q[0],u=iroot(n,3),v=iroot(q[1],3);
  return u**3n===n&&v**3n===q[1]?[q[0]<0n?-u:u,v]:null;
}
function power(a,n,p){let r=1;for(a=mod(a,p);n;n=Math.floor(n/2),a=a*a%p)if(n%2)r=r*a%p;return r;}
function fmod(q,p){const P=BigInt(p),d=Number(q[1]%P);if(!d)throw Error("rational pole");return Number(q[0]%P)*power(d,p-2,p)%p;}
const points=sourceM.map(m=>{
  const delta=3n*m*(4n*N-m**3n), w=iroot(delta,2);
  if(w*w!==delta)throw Error("invalid M");
  const U=frac(12n*N,m),V=frac(12n*N*w,m*m);
  if(fsub(fmul(V,V),fcube(U))[0]!==bCurve||fsub(fmul(V,V),fcube(U))[1]!==1n)throw Error("invalid generator");
  return [U,V];
});
function independence(){
  const tests=[[17,11],[29,19],[37,11],[37,27],[41,6],[53,48]];
  const signatures=points.map(([u])=>tests.reduce((code,[p,e],i)=>{
    if((6n*N)%BigInt(p)===0n||mod(e**3+Number(bCurve%BigInt(p)),p)!==0)throw Error("invalid 2-torsion test");
    const a=mod(fmod(u,p)-e,p);if(!a)throw Error("vanishing 2-descent test");
    return code|((power(a,(p-1)/2,p)===p-1?1:0)<<i);
  },0));
  const pivots=new Map();for(const k of basisIndices){
    let c=signatures[k];while(c){const i=31-Math.clz32(c);if(pivots.has(i))c^=pivots.get(i);else{pivots.set(i,c);break;}}
    if(!c)throw Error("dependent column");
  }
  if(N%7n!==0n||N%49n===0n)throw Error("2-torsion check");
  return {tests,signatures,basisIndices,basisM:basisIndices.map(i=>String(sourceM[i])),rank:pivots.size};
}
// Find normal coordinates aH+bK with ord(H)=m and nK=carry*H.
function groupPrime(p){
  const P=BigInt(p), C=Number((bCurve%P+P)%P);
  const inverse=new Int32Array(p);
  for(let i=1;i<p;i++)inverse[i]=power(i,p-2,p);
  const O=p*p, value=(x,y)=>x*p+y;
  function add(P,Q){
    if(P===O)return Q;if(Q===O)return P;
    const x=Math.floor(P/p), y=P%p, u=Math.floor(Q/p), v=Q%p;
    let m;
    if(x===u){if((y+v)%p===0)return O;m=mod(3*x*x*inverse[2*y%p],p);}
    else m=mod((v-y)*inverse[mod(u-x,p)],p);
    const z=mod(m*m-x-u,p);
    return value(z,mod(m*(x-z)-y,p));
  }
  const pts=[O],ys=Array.from({length:p},()=>[]);
  for(let y=0;y<p;y++)ys[y*y%p].push(y);
  for(let x=0;x<p;x++)for(const y of ys[(x*x%p*x+C)%p])pts.push(value(x,y));
  const size=pts.length;
  function mul(n,P){let R=O;while(n){if(n%2)R=add(R,P);P=add(P,P);n=Math.floor(n/2);}return R;}
  const divisors=[];let tmp=size;
  for(let d=2;d*d<=tmp;d++)if(tmp%d===0){divisors.push(d);while(tmp%d===0)tmp/=d;}
  if(tmp>1)divisors.push(tmp);
  let m=1,H=O;
  for(const P of pts){let order=size;for(const q of divisors)while(order%q===0&&mul(order/q,P)===O)order/=q;if(order>m){m=order;H=P;}if(m===size)break;}
  const n=size/m, cyc=[O],hidx=new Map([[O,0]]);
  for(let a=1;a<m;a++){cyc[a]=add(cyc[a-1],H);hidx.set(cyc[a],a);}
  let K=O,carry=0;
  if(n>1){let found=false;for(const T of pts){
    let S=T,j=1;while(j<=n&&!hidx.has(S)){S=add(S,T);j++;}
    if(j===n){K=T;carry=hidx.get(S);found=true;break;}
  }if(!found)throw Error("no abelian coordinates");}
  const elems=[], coords=new Map();let off=O;
  for(let b=0;b<n;b++){for(let a=0;a<m;a++){const pt=add(cyc[a],off);elems.push(pt);coords.set(pt,[a,b]);}off=add(off,K);}
  if(coords.size!==size)throw Error("group coverage");
  const chars=new Uint8Array(p);for(let a=1;a<p;a++)chars[a*a%p*a%p]=1;
  const factor=M0.map(z=>mod(Number(z%P)*inverse[Number(12n*N%P)],p));
  const rawmask=new Uint8Array(size);
  for(let i=0;i<size;i++){const point=elems[i],x=Math.floor(point/p);let mask=0;
    if(point===O||x===0)mask=7;
    else for(let j=0;j<3;j++)if(chars[(x*factor[j])%p])mask|=1<<j;
    rawmask[i]=mask;
  }
  // A normal pair encodes as a+2*m*b. Adding two such encodings keeps the two
  // coordinates separate before carrying nK into the cyclic H-coordinate.
  const table=new Uint8Array(4*size);
  for(let b=0;b<2*n;b++)for(let a=0;a<2*m;a++)table[a+2*m*b]=rawmask[mod(a+Math.floor(b/n)*carry,m)+m*(b%n)];
  const generators=points.map(([X,Y])=>{const q=coords.get(value(mod(fmod(X,p),p),mod(fmod(Y,p),p)));if(!q)throw Error("bad reduction");return q;});
  return {p,m,n,carry,table,rawmask,generators,size};
}
function makeHalf(group,ids,B){
  const {m,n,carry}=group,w=2*B+1,vec=new Uint16Array(w**3);
  const g=ids.map(i=>group.generators[i]);let j=0;
  for(let x=-B;x<=B;x++)for(let y=-B;y<=B;y++)for(let z=-B;z<=B;z++){
    const a=x*g[0][0]+y*g[1][0]+z*g[2][0],b=x*g[0][1]+y*g[1][1]+z*g[2][1];
    vec[j++]=mod(a+Math.floor(b/n)*carry,m)+2*m*mod(b,n);
  }
  return vec;
}
function eligible(p){
  if(p<7||p%3!==1 || (6n*N*342n*5208n)%BigInt(p)===0n)return false;
  for(const q of points)for(const f of q)if(f[1]%BigInt(p)===0n)return false;
  for(let d=2;d*d<=p;d++)if(p%d===0)return false;
  return true;
}

const prefixPrimes=[97,37,13,43,67,73,79,109,127];
function prepare(B,limit){
  const order=prefixPrimes.concat(Array.from({length:limit+1},(_,i)=>i).filter(p=>eligible(p)&&!prefixPrimes.includes(p)));
  return order.map(p=>{
    const g=groupPrime(p),left=makeHalf(g,basisIndices.slice(0,3),B),right=makeHalf(g,basisIndices.slice(3),B);
    return {...g,left,right};
  });
}
function makeBitset(g,B){
  const blocks=Math.ceil(g.right.length/32);
  // O and x=0 pass all three covers conservatively.
  const allSame=g.rawmask.every(mask=>mask===0||mask===7), channels=allSame?1:3;
  const bits=new Uint32Array(g.size*channels*blocks),byCode=new Int32Array(2*g.size);
  for(let b=0;b<g.n;b++)for(let a=0;a<g.m;a++){
    const code=a+2*g.m*b, base=(a+g.m*b)*channels*blocks;
    byCode[code]=base;
    for(let j=0;j<g.right.length;j++){
      const flags=g.table[code+g.right[j]],off=base+(j>>>5),bit=1<<(j&31);
      if(flags&1)bits[off]|=bit;
      if(channels===3){if(flags&2)bits[off+blocks]|=bit;if(flags&4)bits[off+2*blocks]|=bit;}
    }
  }
  return {bits,byCode,channels};
}
function runSieve(B,limit){
  const groups=prepare(B,limit),prefix=groups.slice(0,prefixPrimes.length),tail=groups.slice(prefix.length);
  const half=groups[0].left.length,middle=(half-1)/2,blocks=Math.ceil(half/32),w=2*B+1;
  const setup=prefix.map(g=>makeBitset(g,B));
  if(setup[0].channels!==1||setup[1].channels!==1)throw Error("common masks");
  if(setup.slice(2).some(g=>g.channels!==3))throw Error("unexpected twist channels");
  const [b0,b1,b2,b3,b4,b5,b6,b7,b8]=setup.map(c=>c.bits);
  const counts=[0,0,0],pass=tail.map(()=>[0,0,0]),survivors=[];
  function decode(id){return [Math.floor(id/(w*w))-B,Math.floor(id/w)%w-B,id%w-B];}
  // Keep the lexicographically nonnegative vector in each {c,-c} pair.
  for(let i=middle;i<half;i++){
    const off=setup.map((s,k)=>s.byCode[prefix[k].left[i]]);
    const leftTail=tail.map(g=>g.left[i]);
    for(let k=i===middle?(middle>>>5):0;k<blocks;k++){
      let cm=b0[off[0]+k]&b1[off[1]+k];
      if(i===middle&&k===(middle>>>5))cm&=(-1<<(middle&31));
      if(cm===0)continue;
      for(let twist=0;twist<3;twist++){
        const kk=k+twist*blocks;
        let live=cm&b2[off[2]+kk]&b3[off[3]+kk]&b4[off[4]+kk]&b5[off[5]+kk]&b6[off[6]+kk]&b7[off[7]+kk]&b8[off[8]+kk];
        while(live){
          const bit=live&(-live),j=32*k+31-Math.clz32(bit);live^=bit;
          if(j>=half)throw Error("padded candidate");
          counts[twist]++;
          let good=true;
          for(let s=0;s<tail.length;s++){
            const g=tail[s];
            if(!(g.table[leftTail[s]+g.right[j]]&(1<<twist))){good=false;break;}
            pass[s][twist]++;
          }
          if(good)survivors.push([twist,decode(i).concat(decode(j))]);
        }
      }
    }
  }
  return {bound:B,fullSignedBox:w**6,signRepresentatives:(w**6+1)/2,primes:groups.map(g=>g.p),
    afterPrefix:counts,countsAfterTail:pass,survivors};
}

function exactAdd(P,Q){
  if(P===null)return Q;if(Q===null)return P;
  const [x,y]=P,[u,v]=Q;
  const dx=fsub(u,x);let slope;
  if(dx[0]===0n){
    if(fadd(y,v)[0]===0n)return null;
    slope=fdiv(fmul(frac(3n),fmul(x,x)),fmul(frac(2n),y));
  }else slope=fdiv(fsub(v,y),dx);
  const x3=fsub(fsub(fmul(slope,slope),x),u);
  return [x3,fsub(fmul(slope,fsub(x,x3)),y)];
}
const exactNeg=P=>P===null?null:[P[0],[-P[1][0],P[1][1]]];
function exactMul(k,P){
  if(k<0)return exactMul(-k,exactNeg(P));
  let R=null;
  while(k){if(k%2)R=exactAdd(R,P);k=Math.floor(k/2);if(k)P=exactAdd(P,P);}
  return R;
}
function exactVector(c){return c.reduce((S,k,j)=>exactAdd(S,exactMul(k,points[basisIndices[j]])),null);}
const keyPoint=P=>P===null?"O":P.map(ftext).join(",");
function checkRelations(){
  const results=[];
  for(const [target,i,j] of [[3,2,1],[7,1,5]]){
    if(keyPoint(exactAdd(points[i],points[j]))!==keyPoint(points[target]))throw Error("integral generator relation");
    results.push(sourceM[target]+"="+sourceM[i]+"+"+sourceM[j]);
  }return results;
}
function columnsFrom(M,W){
  const m2=fmul(M,M),common=fadd(fadd(frac(2n*E*D),fmul(frac(2n*F),M)),m2);
  const denom=fmul(frac(2n),fadd(fsub(frac(D*D),fmul(frac(D),M)),m2));
  const found=[];
  for(const sign of [1n,-1n]){
    const r=fdiv(fadd(common,fmul(frac(sign),fmul(W,m2))),denom);
    const t=fdiv(fsub(fsub(fdiv(fsub(frac(E),fmul(frac(D),r)),M),frac(1n)),r),frac(3n));
    if(r[0]<=r[1]||t[0]<=0n)continue;
    const t1=fadd(t,frac(1n)),tr=fadd(t,r),h=rationalCube(fdiv(frac(D),fsub(fcube(t1),fcube(t))));
    if(h===null||h[0]<=0n)continue;
    const [x,y,z]=[t,t1,tr].map(c=>fmul(c,h));
    if(ftext(fsub(fcube(y),fcube(x)))!==String(D)||ftext(fsub(fcube(z),fcube(x)))!==String(E))throw Error("gap reconstruction");
    found.push([x,y,z].map(ftext));
  }
  return found;
}
function lift(twist,coeff){
  const P=exactVector(coeff);
  if(P===null)return {twist,coeff,point:"O"};
  const [U,V]=P,v=rationalCube(fmul(U,frac(M0[twist],12n*N)));
  if(v===null)return {twist,coeff,point:"noncube"};
  const W=fdiv(V,frac(12n*N)),M=fdiv(frac(M0[twist]),fcube(v));
  if(fsub(fadd(fmul(W,W),frac(3n)),fmul(frac(12n*N,M0[twist]**3n),fcube(fcube(v))))[0]!==0n)throw Error("cover");
  return {twist,coeff,point:[ftext(U),ftext(V)],v:ftext(v),W:ftext(W),M:ftext(M),bothSignsColumns:columnsFrom(M,W)};
}

function smallControl(limit){
  const groups=prepare(1,limit),w=3;
  let vectors=0,comparisons=0,origin=0;
  const lifts=[];
  for(let i=0;i<27;i++)for(let j=0;j<27;j++){
    const decode=k=>[Math.floor(k/9)-1,Math.floor(k/3)%3-1,k%3-1],coeff=decode(i).concat(decode(j));
    const P=exactVector(coeff);
    vectors++;
    if(P===null)origin++;
    else for(let h=0;h<3;h++){if(rationalCube(fmul(P[0],frac(M0[h],12n*N))))lifts.push([h,coeff]);}
    for(const g of groups){
      const p=g.p,Bp=BigInt(p);let mask=7;
      if(P!==null&&P[0][1]%Bp!==0n){
        const U=mod(fmod(P[0],p),p);
        if(U){mask=0;for(let h=0;h<3;h++){
          const X=mod(U*fmod(frac(M0[h],12n*N),p),p);
          if(power(X,(p-1)/3,p)===1)mask|=1<<h;
        }}
      }
      if(mask!==g.table[g.left[i]+g.right[j]])throw Error("independent exact reduction");
      comparisons++;
    }
  }
  return {signedBound:1,vectors,origin,comparisons,finiteCubes:lifts};
}

function torsionControl(){
  const orders=[5,13].map(p=>{
    const b=mod(Number(bCurve%BigInt(p)),p);
    if((6n*N)%BigInt(p)===0n)throw Error("bad reduction");
    let count=1;
    for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(mod(y*y-x*x*x-b,p)===0)count++;
    return [p,count];
  });
  if(orders[0][1]!==6||orders[1][1]!==21||N%7n!==0n||N%49n===0n)throw Error("torsion");
  return {goodReductionOrders:orders,rationalTorsionOrder:1};
}
function report(bound,limit){
  const sieve=runSieve(bound,limit);
  return {
    equation:{D:String(D),E:String(E),N:String(N),b:String(bCurve),M0:M0.map(String)},
    integralPoints:points.map(([U,V],j)=>({M:String(sourceM[j]),U:ftext(U),V:ftext(V)})),
    independent:independence(),torsion:torsionControl(), exactPointRelations:checkRelations(),
    sieve, lifts:sieve.survivors.map(([t,v])=>lift(t,v)),independentControl:smallControl(limit)
  };
}

console.log(JSON.stringify(report(24,607),null,2));
