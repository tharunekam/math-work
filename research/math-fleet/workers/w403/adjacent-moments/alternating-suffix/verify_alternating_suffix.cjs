"use strict";
const {bits,elementary}=require("../translation-bound/verify_translation_bound.cjs");
const Q=945n;
function gcd(a,b){ a=a<0n?-a:a; while(b)[a,b]=[b,a%b]; return a; }
function check(ok){ if(!ok) throw Error("verification failed"); }
function sigma(x,k){ return bits(x).reduce((s,z)=>s+z**BigInt(k),0n); }
function count(x){ return (x.toString(2).match(/1/g)||[]).length; }
function mod(x,m){ return (x%m+m)%m; }
function period(d) {
  let len=1, modpow=2%d;
  while(modpow!==1){modpow=2*modpow%d; ++len;}
  let min=len;
  for(let u=1;u<d;++u) if(gcd(BigInt(u),BigInt(d))===1n) {
    const cycle=BigInt(u)*((1n<<BigInt(len))-1n)/BigInt(d);
    min=Math.min(min,count(cycle));
  }
  return [d,len,min];
}
function invOdd(d,m) {
  let u=1n,a=d,b=m,v=0n;
  while(b){const q=a/b;[a,b]=[b,a%b];[u,v]=[v,u-q*v];}
  check(a===1n);
  return mod(u,m);
}
function ledger(events,stops,end) {
  const points=new Set([0,end,...stops]);
  for(const [pos] of events) if(pos<end) points.add(pos);
  const sorted=[...points].filter(x=>x<=end).sort((a,b)=>a-b);
  let state=0n,out=0n; const rows=[];
  for(let i=0;i+1<sorted.length;++i){
    const start=sorted[i],len=sorted[i+1]-start, base=1n<<BigInt(len);
    for(const [pos,value] of events) if(pos===start) state+=value;
    const low=mod(state*invOdd(Q,base),base);
    rows.push({start,len,den:Number(Q/gcd(state,Q)),state:state.toString(),ones:count(low)});
    out+=low<<BigInt(start);
    state=(state-Q*low)/base;
  }
  return {out,rows};
}
function data(A,h,m,R) {
  const B=1n<<BigInt(h), len=2*m,U=1n<<BigInt(len), P=3n*A-B;
  const X=A+B*(U-1n)/3n, M=1n<<BigInt(R);
  const x=elementary(bits(X),3), p=elementary(bits(3n*X),3);
  const D=12n*x[2]-2n*p[2], E=60n*x[3]-6n*p[3]-6n*X*D;
  const Y=mod(D+M*E,1n<<BigInt(R+len));
  check(X.toString(2).length===h+len-1);
  if(P<0n) {
    check(3n*X===B*(U-1n)+3n*A && 3n*A<B);
    return {positive:false};
  }
  check(P>0n && 3n*X===B*U+P);
  const s=sigma(A,2), t=sigma(P,2), k=sigma(A,3), l=sigma(P,3);
  const d0=Q*t-6n*Q*s+378n*B**2n-315n*P**2n;
  const d1=-630n*P*B,d2=252n*B**2n;
  const e0=35n*P**3n+1890n*P*s+945n*P*t-126n*P*B**2n+18900n*k-1890n*l-300n*B**3n;
  check(Q*D===d0+d1*U+d2*U**2n && mod(Q*E-e0,U)===0n);
  check(Number(Q/gcd(d0,Q))===15 && [189,945].includes(Number(Q/gcd(e0,Q))));
  const result=ledger([[0,d0],[len,d1],[2*len,d2],[R,e0]],[len,R],R+len);
  check(result.out===Y);
  for(const row of result.rows){
    check((BigInt(row.state)<0n?-BigInt(row.state):BigInt(row.state))<(1n<<BigInt(3*h+17)));
    if(row.start===0) check(row.den===15);
    if(row.start>=R) check([189,945].includes(row.den));
  }
  const q0=count(Y%(1n<<BigInt(len))),q1=count(Y>>BigInt(R)),q=q0+q1;
  check((d0-63n*B**2n)%Q===0n);
  check(36*q>=41*len-55*(3*h+17)-1061);
  if(m>=5*h+45) check(q>=m+count(A)+2);
  return {positive:true,Y,d0,d1,d2,e0,q};
}
function initialRun(a,m,R) {
  const V=1n<<BigInt(a),h=a+1,L=2*m;
  const d=data(V-1n,h,m,R);
  check(d.positive && d.d0===-5040n+1890n*V-378n*V**2n);
  check(d.d1===3780n*V-1260n*V**2n && d.d2===1008n*V**2n);
  check(d.e0===25920n-3780n*V-1638n*V**2n+506n*V**3n);
  const events=[[0,-5040n],[a,1890n],[2*a,-378n],[a+L,3780n],[2*a+L,-1260n],
    [2*a+2*L,1008n],[R,25920n],[R+a,-3780n],[R+2*a,-1638n],[R+3*a,506n]];
  const result=ledger(events,[L,R],R+L);
  check(result.out===d.Y);
  for(const row of result.rows) {
    check((BigInt(row.state)<0n?-BigInt(row.state):BigInt(row.state))<65536n);
    if(row.start<L) check([3,15].includes(row.den));
    if(row.start>=R) check([7,21,35,105,189,945].includes(row.den));
  }
  check(12*d.q>=7*L-2415);
  if(m>=1208) check(d.q>=m);
}
function wide(A,h,m,R) {
  const B=1n<<BigInt(h), L=2*m, U=1n<<BigInt(L), M=1n<<BigInt(R), P=3n*A-B;
  const s=Math.min(L,R), end=R+s, modword=1n<<BigInt(end);
  const X=A+B*(U-1n)/3n, u=mod(3n*X,4n*M);
  check(R>=h+1 && R<h+L-1 && P!==0n && B*U%(4n*M)===0n);
  const positive=P>0n, c=positive?0n:4n;
  check(u===P+c*M);
  const a2=sigma(A,2),a3=sigma(A,3);
  const t2=positive?Q*sigma(P,2):Q*sigma(3n*A,2)-315n*B**2n;
  const t3=positive?Q*sigma(P,3):Q*sigma(3n*A,3)-135n*B**3n;
  const u2=(t2+315n*(c*M)**2n)/Q, u3=(t3+135n*(c*M)**3n)/Q;
  if(R<=2000) check(u2===sigma(u,2) && u3===sigma(u,3));
  const x2=a2+B**2n*(U**2n-1n)/15n,x3=a3+B**3n*(U**3n-1n)/63n;
  const e2=(X**2n-x2)/2n,e3=(X**3n-3n*X*x2+2n*x3)/6n;
  const pp2=(u**2n-u2)/2n,pp3=(u**3n-3n*u*u2+2n*u3)/6n;
  const G=(3n*X-u)/M+12n*e2-2n*pp2,H=60n*e3-6n*pp3;
  const Y=mod(G+M*(H-2n*u*G),modword);
  const a0=t2-6n*Q*a2+378n*B**2n-315n*P**2n-c*Q;
  const a1=-630n*P*B,aA=252n*B**2n;
  const e0=35n*P**3n+1890n*P*a2+P*t2-126n*P*B**2n+18900n*a3-2n*t3-300n*B**3n;
  check((a0-(positive?63n:-252n)*B**2n)%Q===0n);
  const events=[[0,a0],[L,a1],[2*L,aA],[R,e0],[h+L-R,Q]];
  const roll=ledger(events,[s,R],end);
  check(roll.out===Y && Y%4n===0n);
  for(const row of roll.rows){
    if(row.start<s) check(row.den===15);
    if(row.start>=R) check([189,945].includes(row.den));
    check((BigInt(row.state)<0n?-BigInt(row.state):BigInt(row.state))<(1n<<BigInt(3*h+17)));
  }
  const low=count(Y% (1n<<BigInt(s))), high=count(Y>>BigInt(R)),t=3*h+17;
  check(4*low>=(positive?3:1)*(s-2*(t+3)) && 18*high>=7*(s-3*(t+35)));
  const linear=positive?0:(R-h+2)*(3*R+h+1)/2;
  if(m>=4096*(h+1) && 8*R>=7*m) check(4*((2*low+3*high)*R+linear)>9*m*R);
  return positive?"positive":"negative";
}
function verify() {
  const periods=[3,7,15,21,35,105,189,945].map(period);
  let general=0,p0=0,n0=0,boundary=0;
  for(let h=1;h<=9;++h) for(let A=1n;A<(1n<<BigInt(h));A+=2n){
    for(const m of [1,7,31,5*h+45]){
      const w=h+2*m-1;
      for(const R of [w,w+Math.floor(m/2),2*w+3]){
        const z=data(A,h,m,R);
        ++general;
        if(z.positive) ++p0; else ++n0;
        if(m===5*h+45) ++boundary;
      }
    }
  }
  let runs=0,large=0;
  for(const a of [2,3,4,8,13,29,61,147,353,1000]) for(const m of [1,9,37,153,1207,1208,1289]){
    const w=a+2*m;
    for(const R of [w,w+a,2*w+2]){ initialRun(a,m,R); ++runs; if(m>=1208) ++large; }
  }
  const wideChecks={positive:0,negative:0}; let largeWide=0;
  for(let h=1;h<=7;++h) for(let A=1n;A<1n<<BigInt(h);A+=2n) {
    for(const m of [10*h+24, 21*h+39]) {
      const w=h+2*m-1;
      for(const R of [Math.ceil(7*m/8), Math.floor(3*m/2), w-1]) ++wideChecks[wide(A,h,m,R)];
    }
    if(A===1n || A===(1n<<BigInt(h))-1n) {
      const m=4096*(h+1);
      ++wideChecks[wide(A,h,m,Math.ceil(7*m/8))]; ++largeWide;
    }
  }
  return {wideChecks,largeWide,largeWideShift:"m >= 4096*(h+1), R >= ceil(7*m/8)",periods,arbitrarySeedChecks:general,positiveSeed:p0,negativeSeed:n0,exactUniformBoundary:boundary,
    varyingInitialRuns:runs,largeInitialRunChecks:large,arbitrarySeedThreshold:"m >= 5*h+45",
    uniformRunThreshold:1208};
}
if(!module.parent) process.stdout.write(JSON.stringify(verify(),null,2)+"\n");
