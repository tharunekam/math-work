import {readFileSync} from 'node:fs';


// Canonical residue in [0, modulus).
function residue(a,n){
  return (a%n+n)%n;
}

function integerGcd(a,b){
  while(b)[a,b]=[b,a%b];
  return a<0n?-a:a;
}

// Return a modular unit inverse, or the exact nontrivial factor exposed by a failed inverse.
function unitInverse(a,n){
  let o=0n,b=1n,m=n;
  a=residue(a,n);
  while(a){
    const k=m/a;
    [m,a]=[a,m%a];
    [o,b]=[b,o-k*b];
  }
  if(m!==1n)throw {
    factor:m.toString()
  }  ;
  return residue(o,n);
}

function lucas(t){
  let a=0n,b=1n;
  for(let i=0;i<t;i++)[a,b]=[b,a+b];
  return 2n*b-a;
}

// Integer Lucas primitiveLucasPart exactQuotient for T divisible by 8, with odd primary Möbius correction.
function primitiveLucasPart(T){
  let n=T;
  while(n%2===0)n/=2;
  const power=T/(4*n),qs=[];
  let t=n;
  for(let q=3;q<=t;q+=2)if(t%q===0){
    qs.push(q);
    while(t%q===0)t/=q;
  }
  let v=1n,w=1n;
  for(let s=0;s<(1<<qs.length);s++){
    let x=n,sign=1;
    for(let j=0;j<qs.length;j++)if((s>>j)&1){
      x/=qs[j];
      sign=-sign;
    }
    if(sign===1)v*=lucas(power*x);
    else w*=lucas(power*x);
  }
  if(v%w)throw Error('primitiveLucasPart exactQuotient');
  let z=v/w;
  for(let q=2n;q<256n;q++)while(z%q===0n)z/=q;
  return z;
}

function dicksonCoefficients(N,a){
  let l=[2n],h=[0n,1n];
  for(let n=2;n<=N;n++){
    const t=[0n,...h];
    for(let j=0;j<l.length;j++)t[j]-=a*l[j];
    [l,h]=[h,t];
  }
  return h;
}

// Series in 1/x of D_N(x,-5)/D_N(x-c,1), through the last coefficient independent of the two unknown levels.
function quotientSeries(F,G,c,m,N){
  const x=Array(N+1).fill(0n);
  for(let i=N;i>=0;i--){
    for(let j=N;j>=1;j--)x[j]=residue(x[j-1]-c*x[j],m);
    x[0]=residue(G[i]-c*x[0],m);
  }
  const h=[1n];
  for(let n=1;n<N;n++){
    let s=F[N-n];
    for(let j=1;j<=n;j++)s-=x[N-j]*h[n-j];
    h.push(residue(s,m));
  }
  return h;
}

// Determinant of the consecutive Hankel minor, with unit-checked elimination over the coefficient ring.
function hankelDeterminant(H,k,start,m){
  let M=Array.from({
    length:k+1
  }  ,(_,i)=>Array.from({
    length:k+1
  }  ,(_,j)=>H[k+1+start+i-j]));
  let z=1n;
  for(let i=0;i<=k;i++){
    let t=i;
    while(t<=k&&M[t][i]===0n)t++;
    if(t>k)return 0n;
    if(t!==i){
      [M[t],M[i]]=[M[i],M[t]];
      z=-z;
    }
    const p=M[i][i],ip=unitInverse(p,m);
    z=residue(z*p,m);
    for(let j=i+1;j<=k;j++){
      const y=residue(M[j][i]*ip,m);
      for(let v=i+1;v<=k;v++)M[j][v]=residue(M[j][v]-y*M[i][v],m);
    }
  }
  return residue(z,m);
}

function trim(a){
  while(a.length&&a.at(-1)===0n)a.pop();
  return a;
}

// Newton interpolation from equally spaced evaluations. The degree bound is supplied by the caller.
function interpolate(vals,m){
  let df=[...vals],bas=[1n],coef=Array(vals.length).fill(0n);
  for(let i=0;i<vals.length;i++){
    for(let j=0;j<bas.length;j++)coef[j]=residue(coef[j]+df[0]*bas[j],m);
    if(df.length===1)break;
    for(let j=0;j<df.length-1;j++)df[j]=residue(df[j+1]-df[j],m);
    df.pop();
    let nx=Array(bas.length+1).fill(0n),iv=unitInverse(BigInt(i+1),m);
    for(let j=0;j<bas.length;j++){
      nx[j+1]+=bas[j];
      nx[j]-=BigInt(i)*bas[j];
    }
    bas=nx.map(y=>residue(y*iv,m));
  }
  return trim(coef);
}

// Monic Euclidean integerGcd, valid simultaneously for all primes dividing the modulus when the inverses exist.
function polynomialGcd(a,b,m){
  a=[...a];
  b=[...b];
  while(b.length){
    let x=[...a];
    const iv=unitInverse(b.at(-1),m);
    while(trim(x).length>=b.length){
      const s=residue(x.at(-1)*iv,m),d=x.length-b.length;
      for(let j=0;j<b.length;j++)x[d+j]=residue(x[d+j]-s*b[j],m);
    }
    a=b;
    b=x;
  }
  if(!a.length)return [];
  let iv=unitInverse(a.at(-1),m);
  return a.map(z=>residue(z*iv,m));
}

// Prove the two determinant polynomials have no common target, in the algebraic closure of every represented field.
function excludeSimpleFibers(N,k,p){
  const F=dicksonCoefficients(N,-5n),G=dicksonCoefficients(N,1n),degrees=[];
  let cur;
  const logs=[];
  for(let t=0;t<=N-2*k-2;t++){
    const deg=(k+1)*(k+1+t),vals=[];
    for(let n=0;n<=deg;n++)vals.push(hankelDeterminant(quotientSeries(F,G,BigInt(n),p,N),k,t,p));
    const a=interpolate(vals,p);
    cur=cur?polynomialGcd(cur,a,p):a;
    logs.push([t,a.length-1,cur.length-1]);
    if(cur.length===1)return {
      success:true,logs
    }    ;
  }
  return {
    success:false,logs,integerGcd:cur.map(String)
  }  ;
}

function shiftPoly(P,c,m){
  let a=[P.at(-1)];
  for(let j=P.length-2;j>=0;j--){
    let z=Array(a.length+1).fill(0n);
    for(let i=0;i<a.length;i++){
      z[i+1]+=a[i];
      z[i]-=c*a[i];
    }
    z[0]+=P[j];
    a=z.map(y=>residue(y,m));
  }
  return trim(a);
}

function makeMonic(P,m){
  const a=trim([...P]);
  if(!a.length)return [];
  const z=unitInverse(a.at(-1),m);
  return a.map(x=>residue(x*z,m));
}

function exactQuotient(a,b,m){
  let r=[...a],s=Array(a.length-b.length+1).fill(0n);
  if(b.at(-1)!==1n)throw Error('nonmonic');
  while(trim(r).length>=b.length){
    const x=r.at(-1),j=r.length-b.length;
    s[j]=x;
    for(let t=0;t<b.length;t++)r[j+t]=residue(r[j+t]-x*b[t],m);
  }
  if(r.length)throw Error('inexact polynomial exactQuotient');
  return trim(s);
}

// Split each anchored pair equality into root strata and maximize the weight of indices at a common Dickson level.
function possibleLevels(xs,D,m){
  const ps=xs.map(([x])=>shiftPoly(D,x,m)),size=xs.map(x=>x[1]);
  let cap=Math.max(...size),parts=0;
  for(let i=0;i<xs.length;i++){
    const dp=ps.map((x,j)=>j===i?[]:makeMonic(x.map((z,t)=>residue(z-ps[i][t],m)),m));
    for(let j=i+1;j<xs.length;j++){
      let h=dp[j];
      const der=h.slice(1).map((v,n)=>residue(v*BigInt(n+1),m));
      h=exactQuotient(h,polynomialGcd(h,der,m),m);
      let seg=[{
        poly:h,wt:size[i]+size[j]
      }
      ];
      for(let k=j+1;k<xs.length;k++){
        const next=[];
        for(const obj of seg){
          let g=polynomialGcd(obj.poly,dp[k],m);
          if(g.length===1){
            next.push(obj);
            continue;
          }
          if(g.length<obj.poly.length)next.push({
            poly:exactQuotient(obj.poly,g,m),wt:obj.wt
          }
          );
          next.push({
            poly:g,wt:obj.wt+size[k]
          }
          );
        }
        seg=next;
      }
      for(const z of seg){
        cap=Math.max(cap,z.wt);
        parts++;
      }
    }
  }
  return [cap,parts];
}

// All symmetric primary cosets of both trace coordinates at odd orbit size N.
function checkOddSymmetricCosets(T,N,m){
  const E=T/N;
  if(E%4)throw Error('missing four cosets');
  const F=[0n,1n];
  for(let i=2;i<T;i++)F.push((F[i-1]+F[i-2])%m);
  const ret={
    x:[],y:[]
  }  ;
  for(const name of ['x','y']){
    for(const h of (name==='x'?[1,3]:[0,1,2,3])){
      const bag=new Map;
      for(let r=0;r<N;r++){
        const f=F[(h*E/4+r*E)%T],a=name==='x'?5n*f%m:(5n*f*f+2n)%m;
        bag.set(a,(bag.get(a)??0)+1);
      }
      const xs=[...bag.entries()];
      for(let i=0;i<xs.length;i++)for(let j=0;j<i;j++){
        const w=integerGcd(m,xs[i][0]-xs[j][0]);
        if(w!==1n)throw {
          factor:String(w)
        }        ;
      }
      if(xs.length!==(N+1)/2||xs.map(x=>x[1]).sort().join(',')!==[1,...Array((N-1)/2).fill(2)].join(','))throw Error('bad symmetric orbit '+T+' '+N+' '+name+' '+h+' '+xs.length+' '+String(m).slice(0,20));
      ret[name].push(possibleLevels(xs,dicksonCoefficients(N,name==='x'?1n:-5n),m));
    }
  }
  return ret;
}

function fibonacciTable(T,m){
  const a=[0n,1n];
  while(a.length<T)a.push((a.at(-2)+a.at(-1))%m);
  return a;
}

// Weighted list of actual Fibonacci traces on a single orbit. Check distinct values specialize distinctly.
function traceCoset(F,T,m,side,o,E,N){
  const b=new Map;
  for(let j=0;j<N;j++){
    const f=F[(o+j*E)%T];
    const w=side==='x'?residue(5n*f,m):residue(5n*f*f+2n,m);
    b.set(w,(b.get(w)??0)+1);
  }
  const a=[...b.entries()];
  for(let i=0;i<a.length;i++)for(let j=0;j<i;j++){
    let g=integerGcd(m,a[i][0]-a[j][0]);
    if(g!==1n)throw {
      factor:String(g)
    }    ;
  }
  return a;
}

// Uniform bounds on the dyadic reflected cosets or on a reflection representative of the squared coset.
function checkDyadicCosets(T,m,kind,low,high){
  const O=T/12,B=O&-O,J=B/2,E=T/B,F=fibonacciTable(T,m);
  if(E%4)throw Error('E');
  const D=dicksonCoefficients(kind==='x'?J:B,kind==='x'?1n:-5n);
  const result=[];
  const X=kind==='x';
  for(const o of (X?[0,E/2]:Array.from({
    length:E/4+1
  }  ,(_,i)=>2*i))){
    if(o<low||o>high)continue;
    const a=traceCoset(F,T,m,kind,o,E,X?B:J);
    let cap=0;
    if(X){
      if(a.length===B)throw Error('not symmetric');
      if(B===64){
        for(let b=0;b<a.length;b+=9){
          cap+=possibleLevels(a.slice(b,b+9),D,m)[0];
        }
        if(cap>19)cap=possibleLevels(a,D,m)[0];
      }
      else cap=possibleLevels(a,D,m)[0];
    }
    else{
      if(a.length<=9)cap=possibleLevels(a,D,m)[0];
      else{
        for(let b=0;b<a.length;b+=8)cap+=possibleLevels(a.slice(b,b+8),D,m)[0];
        if(cap>9)cap=possibleLevels(a,D,m)[0];
      }
    }
    result.push([o,a.length,cap]);
  }
  return result;
}

// Replays the determinant, symmetric-coset and dyadic certificates.
const odd = [[1800,25],[2160,27],[2400,25],[3600,25],[4320,27],[7200,25]];
const largePrimeFloor = 1n << 36n;

function visitPrimitiveFactors(fullPeriod, compute) {
  const stack = [primitiveLucasPart(fullPeriod)];
  const records = [];
  while (stack.length) {
    const modulus = stack.pop();
    if (modulus <= largePrimeFloor) {
      records.push({ small: String(modulus) });
      continue;
    }
    try {
      records.push({ modulus: String(modulus), proof: compute(modulus) });
    } catch (error) {
      if (!error.factor) throw error;
      const divisor = BigInt(error.factor);
      if (divisor <= 1n || divisor >= modulus || modulus % divisor !== 0n)
        throw Error('invalid exact factor obtained from a nonunit');
      stack.push(divisor, modulus / divisor);
    }
  }
  return records;
}

function need(condition, message) {
  if (!condition) throw Error(message);
}

const results = {odd: [], binarySymmetric: [], binarySquared: []};
for (const [d, N] of odd) {
  const determinant = visitPrimitiveFactors(6*d, m => {
    const receipt = excludeSimpleFibers(N,(N-3)/2,m);
    need(receipt.success, 'determinants share a root');
    return receipt.logs;
  });
  const symmetric = visitPrimitiveFactors(6*d, m => {
    const receipt = checkOddSymmetricCosets(6*d,N,m);
    need([...receipt.x,...receipt.y].every(([weight])=>weight<=4),
         'too many values at one Dickson level');
    return receipt;
  });
  results.odd.push({d,N,determinant,symmetric});
}
for (const d of [1920,2880,5760]) {
  const cases = visitPrimitiveFactors(6*d,m => {
    const rows = checkDyadicCosets(6*d,m,'x',0,Infinity);
    need(rows.length===2 && rows.every(r=>r[2] <= (d===2880 ? 4 : 16)),
         'symmetric ordinary orbit exceeded its bound');
    return rows;
  });
  results.binarySymmetric.push({d,cases});
}
let squaredCosets=0;
for (let offset=0;offset<=270;offset+=12) {
  const cases = visitPrimitiveFactors(17280,m => {
    const rows = checkDyadicCosets(17280,m,'y',offset,offset+11);
    need(rows.every(r=>r[2]<=4),'squared orbit exceeded its bound');
    return rows;
  });
  const sets = cases.filter(x=>x.proof).map(x=>x.proof.map(r=>r[0]).join(','));
  need(sets.length && sets.every(a=>a===sets[0]),'unreconciled ring branches');
  squaredCosets+=sets[0].split(',').length;
  results.binarySquared.push({offset,cases});
}
need(squaredCosets===136,'missing dyadic cosets');
const binary = JSON.parse(readFileSync(new URL('./binary-masses.json',import.meta.url),'utf8'));
const scale=1n<<60n;
results.dyadicLower=binary.prefix.map((arr,k)=>{
  const values=arr.map(x=>BigInt(binary.survival[k])+BigInt(x-1112)*scale/4096n);
  need(values.length===483 && values.every(x=>8n*x>scale),'dyadic survival below cutoff');
  return String(values.reduce((x,y)=>x<y?x:y));
});
console.log(JSON.stringify(results));

