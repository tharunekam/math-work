"use strict";
function approximate(n){
 let a=new Float64Array(n).fill(2);
 for(let t=0;t<72;t++){
  let tot=0,w=0;for(let i=0;i<n;i++){tot+=a[i];w+=i*a[i];}
  const b=new Float64Array(n);let left=0;
  for(let i=0;i<n;i++){b[i]=Math.sqrt(n*n*a[i]/w);left+=a[i];w+=2*left-tot;}
  a=b;
 }
 return Array.from(a,(v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}


const G=64, SCALE=1000,QU=1000n, trial=1000000000n,f=1000001n,g=1000000n;
function abs(x){return x<0n?-x:x;}
function ceil(x,y){return x>=0n?(x+y-1n)/y:-((-x)/y);}
function safe(x){const v=Number(x);if(!Number.isSafeInteger(v))throw Error("integer outside safe range");return v;}
function floorDiv(x,y){let h=Math.floor(x/y);if(!Number.isSafeInteger(x)||!Number.isSafeInteger(h*y))throw Error("integer quotient range");if(h*y>x)h--;if((h+1)*y<=x)h++;return h;}
const degrees=[2,3,4,5,6,7,8];
const penalties=[[8,16,32,64],[32,64,128,256],[80,160,320,640],[200,400,800,1600],[512,1024,2048,4096],[1536,3072,6144,12288],[4096,8192,16384,32768]];
function costs(pair,scaleLo,scaleHi){
 const table=degrees.map(()=>new Float64Array(G+1));
 // Enclose the raw product in a bin of width 1/64 and apply both scale enclosures.
 const un=[BigInt(scaleLo)**2n*BigInt(pair)*g*g,BigInt(scaleHi)**2n*BigInt(pair+1)*f*f],ud=[100n**2n*64n*f*f,100n**2n*64n*g*g];
 for(let b=0;b<=G;b++)for(let p=0;p<degrees.length;p++){
  const power=BigInt(degrees[p]),v=un.map((x,i)=>{const d=ud[i]*64n;return ceil(QU*abs(d-x*BigInt(b))**power,d**power);});table[p][b]=safe(v[0]>v[1]?v[0]:v[1]);
 }
 return table;
}
function verify(n0,n1,qNumerator=145,scaleLo=93,scaleHi=104){
 const qD=1000;
 // Cover all possible f(d)/n within the circle sqrt(q) by using radius .40.
 const lookup=[],globalUpper=Array(degrees.length).fill(0),upper=Array(degrees.length).fill(0),where=Array(degrees.length).fill(null);
 for(let n=n0;n<=n1;n++){
  const a=approximate(n),bn=Array.from({length:n},(_,d)=>{const s=Math.floor(d*G/n);return [Math.max(0,s-27),Math.min(G,s+27)];}),N=BigInt(n);
  if(!(0<=scaleLo&&scaleLo<=scaleHi&&scaleHi<=120))throw Error("invalid scale bounds");if(qNumerator>160)throw Error("displacement exceeds radius");
  const pn=penalties.map(ls=>ls.map(lam=>Array.from({length:n},(_,d)=>Float64Array.from({length:G+1},(_,b)=>{
   if(b<bn[d][0]||b>bn[d][1])return 0;
   const t=b*n-d*G;return floorDiv(lam*SCALE*t*t,n*n*G*G);
  }))));
  const allow=penalties.map(ls=>ls.map(lam=>-floorDiv(-lam*SCALE,4*G*G)));
  const total=Array(degrees.length).fill(0);
  for(let i=0;2*i<n;i++){
   const rows=Array.from({length:n},()=>[]);for(let j=0;j<n;j++)if(i!==j){const p=Number(a[i]*a[j]*64n/(trial*trial));if(!lookup[p])lookup[p]=costs(p,scaleLo,scaleHi);rows[Math.abs(i-j)].push(lookup[p]);}
   for(let m=0;m<degrees.length;m++){
    const ls=penalties[m],grid=rows.map(sites=>{let x=new Float64Array(G+1);for(const u of sites)for(let j=0;j<=G;j++)x[j]+=u[m][j];return x;});
    const psi=new Float64Array(G+1);
    // Choose a potential by a discrete slope. Its validity is independent of this choice.
    for(let b=0;b<G;b++){let d=Math.max(1,Math.min(n-1,Math.round(n*(b+.5)/G)));psi[b+1]=psi[b]+grid[d][b+1]-grid[d][b];}
    const sum=ls.map(()=>SCALE);
    for(let d=1;d<n;d++){
      const k=Math.floor(d*G/n),s=d*G-k*n,psiD=-floorDiv(-((n-s)*psi[k]+s*psi[k+1]),n);
      const [left,right]=bn[d],row=grid[d],mx=ls.map(()=>-1e16);
      for(let b=left;b<=right;b++){const y=row[b]-psi[b]+psiD;
       for(let h=0;h<ls.length;h++){const v=y-pn[m][h][d][b];if(v>mx[h])mx[h]=v;}}
      for(let h=0;h<ls.length;h++){sum[h]+=mx[h]+allow[m][h];if(!Number.isSafeInteger(sum[h]))throw Error("row sum range");}
    }
    let best=Infinity;for(let h=0;h<ls.length;h++){
      const x=ceil(BigInt(sum[h])*BigInt(qD)+BigInt(ls[h]*SCALE*qNumerator),N*BigInt(qD));best=Math.min(best,safe(x));}
    total[m]+=best*(2*i===n-1?1:2);if(best>upper[m]){upper[m]=best;where[m]=[n,i];}
   }
  }
  for(let m=0;m<degrees.length;m++)globalUpper[m]=Math.max(globalUpper[m],-floorDiv(-total[m],n));
 }
 return {globalUpper,order:[n0,n1],scaleHundredths:[scaleLo,scaleHi],displacementMaximum:qNumerator+"/1000",degrees,unit:SCALE,upper,attaining:where,potentialGrid:G,penalties};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3]),Number(process.argv[4])||145,Number(process.argv[5])||93,Number(process.argv[6])||104),null,2));