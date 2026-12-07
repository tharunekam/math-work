"use strict";
function check(ok, message) { if (!ok) throw Error(message); }
const mod=(a,p)=>(a%p+p)%p;
function inv(a,p) {
  let [u,v,s,t]=[p,0,mod(a,p),1];
  while(s){const q=Math.floor(u/s);[u,s]=[s,u-q*s];[v,t]=[t,v-q*t];}
  check(u===1,'nonunit');return mod(v,p);
}
function nextRng(seed) {
  let x=seed>>>0;
  return ()=>{x^=x<<13;x^=x>>>17;x^=x<<5;return (x>>>0)/4294967296;};
}
function genericMasks(p,h) {
  const corners=Array.from({length:8},(_,v)=>h.reduce((s,step,i)=>s+(((v>>i)&1)?step:0),0));
  const good=[];
  for(let mask=0;mask<256;mask++) {
    const sums=[0,0,0];
    corners.forEach((n,v)=>{const s=(mask>>v)&1?1:-1;sums[0]+=s;sums[1]+=s*n;sums[2]+=s*(n*n%p);});
    if(sums.every(n=>n%p===0)) good.push(mask);
  }
  return {corners,good};
}
function intervalExample(N,p,jx,jy,jz) {
  const m=8,L=Math.floor(N/(16*m)),M=Math.floor(p/3);
  const h=[N*jx+L-1,N*jy+2,N*jz+Math.floor(L/2)];
  const {corners,good}=genericMasks(p,h);
  check(JSON.stringify(good)==='[105,150]'&&new Set(corners).size===8,'non-generic true cube');
  const H=h.reduce((a,b)=>a+b,0),W=M-H,k=inv(24,N);
  const b=mod(jx*jy*jz,N),freq=Math.round(p*b/(N*N)),c=L/N;
  check(b>=Math.ceil(L/2)&&b<=L && 2*M<p && p<=4*M,'host support and shell');
  const badLow=(Math.floor(W/N)+1)*h.reduce((s,x)=>s+x%N,0);
  const error=(2*badLow+(44/7)*c*W)/p;
  const plusCertificate=(5/6)*W/p-error;
  const minusCertificate=1/(2*(p*b/(N*N)+freq))+error;
  check(plusCertificate-minusCertificate>1/8,'interval spectral gap certificate');
  const phases=Array.from({length:Math.floor(M/N)+2},(_,t)=>{
    const a=mod(t*t,N);return mod(k*mod(a*a,N),N);
  });
  const rng=nextRng(N+19),Q=Array.from({length:3},()=>Math.floor(rng()*p));
  const QT=t=>mod(Q[0]+Q[1]*t+Q[2]*mod(t*t,p),p);
  const A=new Uint8Array(M+1);
  let card=0;for(let n=1;n<=M;n++) {
    A[n]=rng()<(1+Math.cos(2*Math.PI*(QT(n)/p+phases[Math.floor(n/N)]/N)))/2?1:0;
    card+=A[n];
  }
  const dens=card/M,sign=[-1,1,1,-1,1,-1,-1,1];
  const roots=Array.from({length:N},(_,j)=>[Math.cos(2*Math.PI*j/N),Math.sin(2*Math.PI*j/N)]);
  let rp=0,ip=0,rm=0,im=0,ra=0,ia=0;
  for(let n=1;n<=W;n++) {
    let unsigned=1,signed=0;
    for(let v=0;v<8;v++) {
      const site=n+corners[v];
      signed+=sign[v]*phases[Math.floor(site/N)];unsigned*=A[site]-dens;
    }
    const [xr,xi]=roots[mod(signed,N)],angle=-2*Math.PI*mod(freq*n,p)/p,cc=Math.cos(angle),ss=Math.sin(angle);
    rp+=xr*cc-xi*ss;ip+=xr*ss+xi*cc;rm+=xr*cc+xi*ss;im+=xr*ss-xi*cc;ra+=unsigned*cc;ia+=unsigned*ss;
  }
  const norm=(x,y)=>Math.hypot(x,y)/p;
  const plus=norm(rp,ip),minus=norm(rm,im),ensemble=norm(rp+rm,ip+im)/65536,actual=norm(ra,ia);
  check(plus>=plusCertificate && minus<=minusCertificate && ensemble>1/524288,'actual interval spectral data');
  return {N,p,M,window:W,shifts:h,frequency:freq,supportedCardinality:card,
    plusAmplitudeMicrounits:Math.round(1e6*plus),oppositeAmplitudeMicrounits:Math.round(1e6*minus),
    ensembleSignalNanounits:Math.round(1e9*ensemble),empiricalSignalNanounits:Math.round(1e9*actual)};
}
function leastPrimeAboveSquare(N) {
  for(let p=N*N+1;;p++) {let ok=true;for(let i=2;i*i<=p;i++)if(p%i===0){ok=false;break;}if(ok)return p;}
}
const receipt={models:[intervalExample(2053,leastPrimeAboveSquare(2053),2,2,4),
  intervalExample(4093,leastPrimeAboveSquare(4093),2,3,5)],allChecksPassed:true};
if(typeof module!=='undefined') console.log(JSON.stringify(receipt,null,2));
