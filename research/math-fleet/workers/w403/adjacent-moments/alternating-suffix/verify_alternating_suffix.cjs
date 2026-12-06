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
  check(36*q>=23*len-37*(3*h+17)-1007);
  if(m>=15*h+171) check(q>=m+count(A)+2);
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
function verify() {
  const periods=[3,7,15,21,35,105,189,945].map(period);
  let general=0,p0=0,n0=0,boundary=0;
  for(let h=1;h<=9;++h) for(let A=1n;A<(1n<<BigInt(h));A+=2n){
    for(const m of [1,7,31,15*h+171]){
      const w=h+2*m-1;
      for(const R of [w,w+Math.floor(m/2),2*w+3]){
        const z=data(A,h,m,R);
        ++general;
        if(z.positive) ++p0; else ++n0;
        if(m===15*h+171) ++boundary;
      }
    }
  }
  let runs=0,large=0;
  for(const a of [2,3,4,8,13,29,61,147,353,1000]) for(const m of [1,9,37,153,1207,1208,1289]){
    const w=a+2*m;
    for(const R of [w,w+a,2*w+2]){ initialRun(a,m,R); ++runs; if(m>=1208) ++large; }
  }
  return {periods,arbitrarySeedChecks:general,positiveSeed:p0,negativeSeed:n0,exactUniformBoundary:boundary,
    varyingInitialRuns:runs,largeInitialRunChecks:large,arbitrarySeedThreshold:"m >= 15*h+171",
    uniformRunThreshold:1208};
}
if(!module.parent) process.stdout.write(JSON.stringify(verify(),null,2)+"\n");
