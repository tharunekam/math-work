/* Exact BigInt replay of the rational norm-frame and general quadratic-form proofs.
   Run: node replay_rational_quadratic_height.mjs */
const ok=(cond,why)=>{if(!cond) throw Error(why);};
const gcd=(a,b)=>{while(b) [a,b]=[b,a%b];return a<0n?-a:a;};
const square=x=>x*x;
const C={binaryForms:0,completedSquares:0,frames:0,integerFrameSites:0,framePairIdentities:0,
  primeWitnesses:0,nontrivialPrimeWitnesses:0,inertTests:0,nonIntegralCoordinateModels:0,
  maximumReducedDenominator:"0",heightThresholds:0};
const primes=[];
for(let p=2;p<=900;p++) if(!primes.some(q=>p%q===0))primes.push(p);
function inert(c) {
  return primes.filter(p=>p%4===3 && c%p!==0 && Array.from({length:p},(_,u)=>u*u%p).includes(c%p)).slice(0,6);
}
for(let a=1;a<=8;a++) for(let c=1;c<=9;c++) for(let b=-6;b<=6;b++) {
  const q=4*a*c-b*b;
  if(q<=0) continue;
  C.binaryForms++;
  for(let u=-8;u<=8;u++) for(let v=-8;v<=8;v++) {
    ok((2*a*u+b*v)**2+q*v*v===4*a*(a*u*u+b*u*v+c*v*v),"completed square");
    C.completedSquares++;
  }
}
let maxDen=0n;
for(const q0 of [1,2,3,5,6,7,11,13,17,19,23,31,47,59,83,91,119,127,239,419]) {
  const q=BigInt(q0), ps=inert(q0);
  ok(ps.length===6,"supply of eligible primes");
  for(const p of ps) for(let u=0;u<p;u++) for(let v=0;v<p;v++) {
    ok(((u*u+q0*v*v)%p===0)===(u===0&&v===0),"anisotropy");
    C.inertTests++;
  }
  for(const t0 of [1,2,11,125,65537]) for(const k0 of [1,3,17]) {
    const t=BigInt(t0),k=BigInt(k0), den=t*t+q*k*k, rot=t*t-q*k*k, skew=2n*t*k;
    for(const size of [5,9,15]) {
      const n=size*size,N=BigInt(n), M=7n, V=11n;
      const denom=den*V, sites=[];
      for(let i=0;i<size;i++) for(let j=0;j<size;j++) {
        const x=BigInt(i),y=BigInt(j),X=M*(rot*x-q*skew*y)+13n*denom,Y=M*(skew*x+rot*y)-5n*denom;
        maxDen=[maxDen,denom/gcd(X,denom),denom/gcd(Y,denom)].reduce((a,b)=>a>b?a:b);
        sites.push({x,y,X,Y});
      }
      if(sites.some(z=>z.X%denom||z.Y%denom))C.nonIntegralCoordinateModels++;
      const dist=(a,b)=>square(a.x-b.x)+q*square(a.y-b.y);
      const anchor=sites[0],end=sites.at(-1),L=dist(anchor,end);
      const normden=M*M*den*den;
      const sig=x=>{
        const U=L+dist(anchor,x)-dist(end,x);
        const aug=2n*((end.X-anchor.X)*(x.X-anchor.X)+q*(end.Y-anchor.Y)*(x.Y-anchor.Y));
        const det=2n*q*((end.X-anchor.X)*(x.Y-anchor.Y)-(end.Y-anchor.Y)*(x.X-anchor.X));
        ok(aug===normden*U && det%normden===0n,"integer frame");
        const F=det/normden;
        ok(F*F===q*(4n*L*dist(anchor,x)-U*U),"integral square");
        C.integerFrameSites++;
        return {F,U};
      };
      const coords=sites.map(sig),hist=new Map();
      for(let i=0;i<n;i++) for(let j=0;j<i;j++) {
        const a=coords[i],b=coords[j],ell=dist(sites[i],sites[j]);
        ok(square(sites[i].X-sites[j].X)+q*square(sites[i].Y-sites[j].Y)===normden*ell,"normalized input");
        ok(square(a.F-b.F)+q*square(a.U-b.U)===4n*q*L*ell,"frame pair identity");
        hist.set(ell,(hist.get(ell)||0)+1);
        C.framePairIdentities++;
      }
      const rare=[...hist].filter(([_,v])=>v<=n).map(([v])=>v), H=rare.reduce((x,y)=>x>y?x:y);
      ok(hist.get(L)<=n,"rare anchor");
      const all=[...hist.keys()].map(x=>4n*q*L*x).sort((a,b)=>a<b?-1:a>b?1:0);
      const product=rare.reduce((s,x)=>s*4n*q*L*x,1n);
      let ww=1n,P=1n,D=0n;
      while(N**D<H)D++;
      for(let j=0;j<ps.length;j++) {
        const p=BigInt(ps[j]);let w=1n;
        while(w*p*p<N) w*=p*p;
        const target=all.findLast(x=>x%w===0n);
        ok(target!==undefined && hist.get(target/(4n*q*L))<=n,"global rare witness");
        ww*=w; P*=p*p;
        ok(product%ww===0n && N**BigInt(j+1)<=P*ww,"coprime product");
        if(P<N && 4n*q<=N) {
          ok(BigInt(j+1)<=(2n*D+1n)*BigInt(rare.length),"metric height consequence");
          C.heightThresholds++;
        }
        C.primeWitnesses++;if(w>1n) C.nontrivialPrimeWitnesses++;
      }
      C.frames++;
    }
  }
}
C.maximumReducedDenominator=maxDen.toString();
console.log(JSON.stringify(C,null,2));
