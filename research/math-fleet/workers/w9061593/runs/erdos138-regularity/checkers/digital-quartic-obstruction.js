"use strict";
function check(value,why) { if (!value) throw Error(why); }
function isPrime(n) { if (n<2) return false; for (let q=2;q*q<=n;q++) if (n%q===0) return false; return true; }
function mod(n,p) {return (n%p+p)%p;}
function inv(a,p) {
  let [r,t,rr,tt]=[p,0,mod(a,p),1];
  while (rr) {const k=Math.floor(r/rr);[r,rr]=[rr,r-k*rr];[t,tt]=[tt,t-k*tt];}
  check(r===1,'field inversion');return mod(t,p);
}
function digitCase(N, direct) {
  check(isPrime(N),'digit base not prime');
  let p=N*N+1; while(!isPrime(p)) p++;
  const m=8, L=Math.floor(N/(16*m)), denominator=N*N;
  const k=inv(24,N);
  function mark(x,y,z) {
    const residue=mod(x*y*z,N), b=residue>N/2?residue-N:residue;
    if(Math.abs(b)>L) return null;
    const s=Math.floor((2*p*b+denominator)/(2*denominator));
    const error=p*b-denominator*s;
    const cell=Math.min(4*m-1,Math.floor((2*error+denominator)*2*m/denominator));
    return {b,s,cell};
  }
  const labels=Array(4*m).fill(0);
  for(let x=1;x<=L;x++) for(let y=1;y<=L;y++) for(let z=1;z<=L;z++) {
    const a=mark(x,y,z);if(a) labels[a.cell]++;
  }
  const cell=labels.indexOf(Math.max(...labels));
  check(labels[cell]*16*m*4*m>=L**3,'selected cell too sparse');
  const indices=(x,y,z)=> x*y*z>0 && x<=L && y<=L && z<=L && mark(x,y,z)?.cell===cell;
  const exception=3*L*(N+1)+3*L*(Math.floor(p/N)+1);
  check(7/11-44*L/(7*N)-2*exception/p>2/5,'rational Fourier certificate');
  let rects=0,active=0,distinctValues=0,multipleOrigins=0,actualLineTests=0;
  for(const dx of [-2,-1,1,2]) for(const dy of [-2,-1,1,2]) {
    const points=[],outputs=new Set();
    for(let z=1;z<=L;z++) {
      let fixed=null, origins=0;
      for(let x=1;x<=L;x++) for(let y=1;y<=L;y++) {
        const pairs=[[x,y],[x+dx,y],[x,y+dy],[x+dx,y+dy]];
        if(!pairs.every(([a,b])=>indices(a,b,z))) continue;
        const vals=pairs.map(([a,b])=>mark(a,b,z));
        const signed=(key)=>vals[0][key]-vals[1][key]-vals[2][key]+vals[3][key];
        const bb=signed('b'),ss=signed('s');
        check(mod(bb-dx*dy*z,N)===0,'rectangle residue');
        check(Math.abs(bb)<=4*L && Math.abs(p*bb-denominator*ss)*2*m<denominator,'rectangle transport residual');
        check(fixed===null || fixed===ss,'independent origins');
        fixed=ss;origins++;rects+=L**3;
      }
      if(fixed!==null) {
        check(!outputs.has(fixed),'noninjective true rectangle map');
        outputs.add(fixed);distinctValues++;
        if(origins>1)multipleOrigins++;
        for(let i=0;i<L;i++)points.push([N*z+i,fixed]);
      }
    }
    if(points.length)active++;
    if(points.length>1) {
      const lines=new Map();
      const sample = points.length<=64 ? points : points.filter(([t]) => [0,Math.floor(L/2),L-1].includes(t%N));
      for(let i=0;i<sample.length;i++)for(let j=i+1;j<sample.length;j++) {
        const [x,u]=sample[i],[y,v]=sample[j];
        const a=mod((u-v)*inv(x-y,p),p),c=mod(u-a*x,p);
        lines.set(a+','+c,[a,c]);
      }
      for(const [a,c] of lines.values()) {
        check(points.filter(([t,v])=>mod(a*t+c-v,p)===0).length<=L,'too many physical affine agreements');
        actualLineTests++;
      }
    }
  }
  // Compute the full actual third mixed derivative in the original prime
  // field, including every low-digit carry and physical wrap, on chosen triples.
  const fft=[];
  if(direct) {
    const roots=Array.from({length:N},(_,a)=>[Math.cos(2*Math.PI*a/N),Math.sin(2*Math.PI*a/N)]);
    const phases=Array.from({length:Math.floor((p-1)/N)+1},(_,j)=>{
      const j2=mod(j*j,N);return mod(k*mod(j2*j2,N),N);
    });
    const val=t=>phases[Math.floor((t%p)/N)];
    const triples=[];
    for(let x=1;x<=L && triples.length<2;x++)for(let y=1;y<=L && triples.length<2;y++)for(let z=1;z<=L && triples.length<2;z++)
      if(indices(x,y,z))triples.push([x,y,z]);
    for(const [jx,jy,jz] of triples) {
      const x=N*jx+L-1,y=N*jy+1,z=N*jz+Math.floor(L/2);
      const {s}=mark(jx,jy,jz);
      let re=0,im=0;
      for(let u=0;u<p;u++) {
        const exponent=mod(val(u+x+y+z)-val(u+x+y)-val(u+x+z)-val(u+y+z)
          +val(u+x)+val(u+y)+val(u+z)-val(u),N);
        const [a,b]=roots[exponent],theta=-2*Math.PI*mod(s*u,p)/p;
        const c=Math.cos(theta),d=Math.sin(theta);re+=a*c-b*d;im+=a*d+b*c;
      }
      const magnitude=Math.hypot(re,im)/p;
      check(magnitude>0.4,'direct Fourier coefficient');
      fft.push({shifts:[x,y,z],frequency:s,coefficientMicrounits:Math.round(magnitude*1e6)});
    }
  }
  return {N,p,L,retainedDigitTriples:labels[cell],activeNondegenerateDirections:active,
    physicalRectangleOriginAndZCombinations:rects,distinctMarkedHighDigits:distinctValues,
    highDigitsWithSeveralOrigins:multipleOrigins,actualLineTests,fullFourierCoefficients:fft};
}
const receipt={models:[digitCase(521,true),digitCase(1009,true),digitCase(4093,false)],allChecksPassed:true};
if (typeof module!=='undefined') console.log(JSON.stringify(receipt,null,2));
