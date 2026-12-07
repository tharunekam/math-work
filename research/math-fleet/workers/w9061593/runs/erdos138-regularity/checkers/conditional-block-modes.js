"use strict";
const p=5;
const wrap=x=>(x%p+p)%p;
function check(b,s){if(!b)throw Error(s);}
function field(fn){return Array.from({length:p},(_,x)=>Array.from({length:p},(_,y)=>fn(x,y)));}
function convolution(a,b) {
  const c=field(()=>0n);
  for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(a[x][y])for(let z=0;z<p;z++)for(let t=0;t<p;t++)
    c[(x+z)%p][(y+t)%p]+=a[x][y]*b[z][t];
  return c;
}
const marginal=a=>a.map(row=>row.reduce((u,v)=>u+v,0n));
const energy=(a,b)=>a.reduce((n,t,x)=>n+t*b[wrap(-x)],0n);
function biasedPower(mu){
  const rho=convolution(mu,field((x,v)=>mu[wrap(-x)][wrap(-v)]));
  const R=[field((x,v)=>x===0&&v===0?1n:0n)];
  for(let i=1;i<=8;i++)R.push(convolution(R[i-1],rho));
  const r=R.map(marginal),modes=R.map(a=>a.map(row=>row.indexOf(row.reduce((x,y)=>x>y?x:y))));
  const C=r[8][0],bad=C-R[8][0][0];if(C===0n)return null;
  const spectra=[];
  let modeChecks=0,merges=0,positiveMismatches=0;
  for(let i=1;i<=7;i++) {
    check(energy(r[i],r[8-i])===C,'total physical marginal');
    let loss=0n;
    for(let t=0;t<p;t++)loss+=(r[i][t]-R[i][t][modes[i][t]])*r[8-i][wrap(-t)];
    check(loss<=bad,'individual conditional mode');
    spectra[i]=r[i].map((v,t)=>v*r[8-i][wrap(-t)]);
    for(let j=1;i+j<=7;j++){
      let defect=0n,total=0n;
      for(let u=0;u<p;u++)for(let v=0;v<p;v++) {
        const weight=r[i][u]*r[j][v]*r[8-i-j][wrap(-u-v)];total+=weight;
        if(wrap(modes[i][u]+modes[j][v])!==modes[i+j][(u+v)%p])defect+=weight;
      }
      check(total===C&&defect<=3n*bad,'actual binary merge');
      if(defect>0n)positiveMismatches++;
      merges++;
    }
    modeChecks++;
  }
  const complement=convolution(R[7],mu);
  const cm=marginal(complement),raw=marginal(mu);
  let singleLoss=0n,total=0n;
  for(let x=0;x<p;x++){
    const nv=mu[x].reduce((a,b)=>a>b?a:b);
    singleLoss+=(raw[x]-nv)*cm[x];total+=raw[x]*cm[x];
  }
  check(total===C&&singleLoss<=bad,'energy-biased physical original marks');
  return {spectra,bad,C,modeChecks,merges,positiveMismatches};
}
function positive(a,b){if(a>=0n&&b>=0n)return true;if(a<0n&&b<=0n)return false;
  return a>=0n?a*a>=5n*b*b:a*a<=5n*b*b;}
let checks=0,merges=0,positiveMismatches=0,positiveSpectra=0,rows=0;
for(let k=1;k<=12;k++) {
  let s=k;const rand=()=>{s=(1664525*s+1013904223)>>>0;return s/2**32;};
  const B=field(()=>Array.from({length:p},()=>rand()<(k<=4?0.77:0.55)?1:0));
  const f=field((x,y)=>Array.from({length:p},(_,z)=>(k<=4?wrap(x*y*z+(rand()<0.13?1:0)):Math.floor(p*rand()))));
  const hRows=[];
  for(let h=0;h<p;h++) {
    const mu=field(()=>0n);
    for(let x=0;x<p;x++)for(let y=0;y<p;y++)for(let z=0;z<p;z++){
      const u=wrap(x+1),v=wrap(y+h);
      if(B[x][y][z]&&B[u][y][z]&&B[x][v][z]&&B[u][v][z])
        mu[z][wrap(f[x][y][z]-f[u][y][z]-f[x][v][z]+f[u][v][z])]++;
    }
    const q=biasedPower(mu);if(q===null){hRows[h]=Array.from({length:8},()=>Array(p).fill(0n));continue;}hRows[h]=q.spectra;
    checks+=q.modeChecks;merges+=q.merges;positiveMismatches+=q.positiveMismatches;rows++;
  }
  for(let j=1;j<=7;j++)for(let t=0;t<p;t++)for(const [v,w] of [[1,2],[2,1]]) {
    const a=hRows[0][j][t],b=hRows[v][j][t],c=hRows[w][j][t];
    check(hRows[4][j][t]===hRows[1][j][t]&&hRows[3][j][t]===hRows[2][j][t]
      &&positive(2n*a-b-c,b-c),'true tilted raw positive definiteness');positiveSpectra++;
  }
}
const high=field((x,v)=>v===wrap(2*x+1)?(1n<<70n)*BigInt(x+1):0n);high[2][4]+=1n;
const rare=biasedPower(high);
check(rare.bad>0n&&(rare.bad<<43n)<rare.C&&positiveMismatches>0,'nonvacuous empirical errors');
const receipt={actualRawRows:rows,conditionalModeChecks:checks,conditionalMerges:merges,
  mergesWithActualMismatch:positiveMismatches,rawPositiveSpectrumChecks:positiveSpectra,
  rareDefectNumerator:rare.bad.toString(),rarePhysicalMass:rare.C.toString(),allChecksPassed:true};
if(typeof module!=='undefined')console.log(JSON.stringify(receipt,null,2));
