'use strict';
function certifyOddRank(rank) {
  const absolute = n => n < 0n ? -n : n;
  function gcd(a, b) {
    a = absolute(a); b = absolute(b);
    while (b) [a, b] = [b, a % b];
    return a;
  }
  function sqrt(n) {
    if (n < 2n) return n;
    let v = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
    while (true) {
      const w = (v + n/v) / 2n;
      if (w >= v) return v;
      v = w;
    }
  }
  function fraction(a, b) {
    const g = gcd(a, b);
    return [a/g, b/g];
  }
  function squareBound(A) {
    const degree = A.length - 1, d = degree / 2, lead = sqrt(A[degree]);
    if (degree % 2 || lead ** 2n !== A[degree]) throw Error('No rational leading square root');
    const Q = Array(d + 1);
    Q[d] = [lead, 1n];
    for (let j = 1; j <= d; j++) {
      let [a,b] = [A[degree-j], 1n];
      for (let i = 1; i < j; i++) {
        const [v,w] = Q[d-i], [x,y] = Q[d-j+i];
        [a,b] = fraction(a*w*y-b*v*x, b*w*y);
      }
      Q[d-j] = fraction(a, b*2n*lead);
    }
    const D = Q.reduce((d,[,b]) => d/gcd(d,b)*b, 1n);
    const R = Q.map(([a,b]) => a*(D/b)), U = A.map(v => D*D*v);
    for (let i=0; i<=d; i++) for (let j=0; j<=d; j++) U[i+j] -= R[i]*R[j];
    if (U.slice(d).some(x => x !== 0n)) throw Error('Residual too large');
    const lattice = R.slice(1).reduce(gcd,D), r = (R[0]%lattice + lattice)%lattice;
    const distance = r < lattice-r ? r : lattice-r;
    if (!distance) throw Error('No separation');
    const norm = v => v.reduce((s,x) => s+absolute(x),0n);
    const T = [2n,2n*norm(R.slice(0,d))/R[d]+2n,2n*norm(U)/(R[d]*distance)+2n].reduce((x,y)=>x>y?x:y);
    return {D,R,U:U.slice(0,d),distance,T};
  }
  function prime(p) {
    for (let d=2; d*d<=p; d++) if (p%d===0) return false;
    return p>=2;
  }
  const scale = 1n << BigInt(rank-4);
  const slopes = [6n,12n,...Array.from({length:rank-2},(_,i) => 18n<<BigInt(i))].map(a => a*scale);
  let poly = [1n];
  for (const slope of slopes) {
    const next = Array(poly.length+1).fill(0n);
    poly.forEach((a,i) => { next[i] += a; next[i+1] += a*slope; });
    poly = next;
  }
  const moduli = [256,243,...Array.from({length:1398},(_,i)=>i+3).filter(prime)];
  function localTest(p,s,A) {
    const m=BigInt(p), c=A.map(v=>Number(v%m)), factor=slopes.map(v=>Number(v%m)), s0=Number(s%m);
    const fourth = x=>((x*x%p)**2)%p, powers=new Uint8Array(p), allow=new Uint8Array(p);
    for(let i=0;i<p;i++) powers[fourth(i)]=1;
    for(let x=0;x<p;x++) {
      const u=fourth(x);
      if (p!==256 && p!==243 && p%8!==1 && factor.some(v=>(v*s0*u+1)%p===0)) continue;
      let value=0;
      for(let j=c.length-1;j>=0;j--) value=(value*u+c[j])%p;
      allow[x]=powers[value];
    }
    return {p,allow,count:allow.reduce((a,b)=>a+b,0)};
  }
  function wheel(tests) {
    let modulus=1, words=[0];
    for (const t of tests) {
      const next=[];
      for(const r of words) for(let j=0;j<t.p;j++) {
        const v=r+j*modulus;
        if(t.allow[v%t.p]) next.push(v);
      }
      modulus*=t.p; words=next;
    }
    return {modulus,words};
  }
  function inverse(a,m) {
    let [r,s]=[BigInt(a),BigInt(m)],[v,w]=[1n,0n];
    while(s){const q=r/s;[r,s]=[s,r-q*s];[v,w]=[w,v-q*w];}
    if(r!==1n) throw Error('Moduli not coprime');
    return Number((v%BigInt(m)+BigInt(m))%BigInt(m));
  }
  const results=[];
  for(let alpha=0; alpha<4; alpha++) for(let beta=0; beta<4; beta++) {
    const s=2n**BigInt(alpha)*3n**BigInt(beta), K=poly.slice(1).map((v,i)=>v*s**BigInt(i+1));
    const content=K.reduce(gcd,0n);
    let c=1n;
    for(const p of [2n,3n]) while(content%(p*c)**4n===0n) c*=p;
    const A=K.map(v=>v/c**4n), tables=[];
    let obstruction=null;
    for(const p of moduli){
      const table=localTest(p,s,A);
      if(!table.count){obstruction=p;break;}
      tables.push(table);
    }
    if(obstruction){results.push({s:String(s),contentRoot:String(c),obstruction});continue;}
    const tail=squareBound(A), top=sqrt(sqrt(tail.T-1n));
    const forcedPrimes=tables.filter(t=>t.p!==243&&t.p!==256&&t.count===1&&t.allow[0]).map(t=>t.p);
    const stride=forcedPrimes.reduce((v,p)=>v*BigInt(p),1n), quotient=top/stride;
    if(quotient>BigInt(Number.MAX_SAFE_INTEGER)) throw Error('Reduced index exceeds the exact integer range');
    const limit=Number(quotient),tests=tables.filter(t=>!forcedPrimes.includes(t.p)&&t.count<t.p).map(t=>{
      const step=Number(stride%BigInt(t.p));
      return {...t,allow:Uint8Array.from(t.allow,(_,i)=>t.allow[i*step%t.p])};
    }).sort((a,b)=>a.count/a.p-b.count/b.p);
    let examined=0;const survivors=[];
    function check(y,remaining){
      if(y===0)return;
      if(!Number.isSafeInteger(y)||y<0||y>limit)throw Error('Bad enumeration index');
      examined++;
      for(const t of remaining)if(!t.allow[y%t.p])return;
      const x=BigInt(y)*stride, u=x**4n, value=A.reduceRight((v,a)=>v*u+a,0n), root=sqrt(sqrt(value));
      survivors.push({x:String(x),fourthPower:root**4n===value});
    }
    let wheels;
    if(rank!==27) {
      const selected=[],remaining=[];let product=1,wordCount=1;
      for(const t of tests){
        if(product*t.p>Math.max(1,limit)*3||wordCount*t.count>16384){remaining.push(t);continue;}
        selected.push(t);product*=t.p;wordCount*=t.count;
      }
      const w=wheel(selected);
      for(const r of w.words) for(let y=r||w.modulus;y<=limit;y+=w.modulus)check(y,remaining);
      wheels={modulus:w.modulus,classes:w.words.length};
    } else {
      const first=[53,349,61,101,29,7],second=[173,157,197,109,37];
      const build=items=>wheel(items.map(p=>{const t=tests.find(q=>q.p===p);if(!t)throw Error('Missing wheel table');return t;}));
      const left=build(first),right=build(second),W=left.modulus,M=right.modulus,inv=inverse(W,M),split=16384;
      if(2*M*split>Number.MAX_SAFE_INTEGER||Math.floor(Math.max(W,M)/split**2)*M>Number.MAX_SAFE_INTEGER)throw Error('Inexact modular multiplication');
      if(limit/W>=M)throw Error('More than one circular period');
      function lift(v){
        const lo=v%split,hi=(v-lo)/split,mid=hi%split,head=(hi-mid)/split;
        const partial=((head*inv%M)*split+mid*inv)%M;
        return (partial*split+lo*inv)%M;
      }
      const sorted=Float64Array.from(right.words,lift);sorted.sort();
      const remaining=tests.filter(t=>!first.includes(t.p)&&!second.includes(t.p));
      function visit(r,base,lower,upper,wrap){
        let i=0,j=sorted.length;
        while(i<j){const k=(i+j)>>>1;if(sorted[k]<lower)i=k+1;else j=k;}
        while(i<sorted.length&&sorted[i]<=upper){check(r+(sorted[i]+wrap-base)*W,remaining);i++;}
      }
      for(const r of left.words){
        if(r>limit)continue;
        const base=lift(r),last=base+Math.floor((limit-r)/W);
        visit(r,base,base,Math.min(last,M-1),0);
        if(last>=M)visit(r,base,0,last-M,M);
      }
      wheels={first,second,modulusA:W,modulusB:M,classesA:left.words.length,classesB:right.words.length};
    }
    results.push({s:String(s),contentRoot:String(c),A:A.map(String),D:String(tail.D),R:tail.R.map(String),U:tail.U.map(String),
      b:String(tail.distance),T:String(tail.T),top:String(top),forcedPrimes,stride:String(stride),limit:String(quotient),wheels,examined,survivors});
  }
  return {rank,results};
}
if(require.main===module){
  const actual=[7,11,15,19,23,27].map(certifyOddRank);
  require('node:assert/strict').deepEqual(actual,require('./verified.json'));
  console.log(JSON.stringify(actual));
}
