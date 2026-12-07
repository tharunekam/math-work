"use strict";
const fs=require("node:fs"),path=require("node:path");
const source=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
function recoveredTriple(input, complementary) {
  const [a,b,c,mode,p]=input,S=[a,b,c],D=a*b*c,period=2*mode*D;
  const P=BigInt(p),f=new Uint32Array(6*D+2);f[1]=1;
  for(let i=2;i<f.length;i++)f[i]=(f[i-1]+f[i-2])%p;
  const returns=n=>f[n]===0&&f[n+1]===1,divs=[...new Set([2,...mode===3?[3]:[],...S])].sort((u,v)=>u-v);
  for(let q=2;q*q<=p;q++)if(p%q===0)throw Error("composite modulus");
  if(!returns(period)||divs.some(q=>returns(period/q)))throw Error("incorrect exact period");
  const square=n=>Number(BigInt(f[n])**2n%P),half=period/2,diff=square(half);
  for(let j=0;j<6;j++)for(let t=0;t<D;t++) {
    const n=6*t+j,next=(n+half)%(6*D),neg=(6*D-n)%(6*D);
    if(square(next)!==(square(n)+(j%2?p-diff:diff))%p||square(neg)!==square(n))throw Error("phase symmetry");
  }
  const sides=[2,4].map(h=>Array.from({length:D},(_,i)=>f[6*i+h]));
  const reps=mode===1?[0]:[0,1],result=[];
  for(const j of reps) {
    const sq=Array.from({length:D},(_,t)=>square(6*t+j)),rows=[];
    let cells=null;
    if(!complementary){
      let at=0;cells=new Float64Array(2*D*D);
      for(let t=0;t<D;t++)for(let h=0;h<2;h++)for(const x of sides[h]){
        let r=x+sq[t];if(r>=p)r-=p;cells[at++]=r*(2*D)+2*t+h;
      }
      cells.sort();
    }
    for(let mask=1;mask<8;mask++){
      const comp=S.reduce((n,q,i)=>mask>>i&1?n:n*q,1);let bestA=0,bestB=0,both=0;
      if(!complementary){
        const stamp=new Int32Array(comp).fill(-1),A=new Uint32Array(comp),B=new Uint32Array(comp);
        for(const key of cells){
          const r=Math.floor(key/(2*D)),id=key-r*(2*D),g=(id>>1)%comp;
          if(stamp[g]!==r){stamp[g]=r;A[g]=0;B[g]=0}
          if(id&1)B[g]++;else A[g]++;
          bestA=Math.max(bestA,A[g]);bestB=Math.max(bestB,B[g]);both=Math.max(both,A[g]+B[g]);
        }
      }else{
        if(2*p>2**32)throw Error("unsupported group radix");
        const group=new Uint32Array(2*D*D/comp);
        for(let g=0;g<comp;g++){
          let at=0;for(let t=g;t<D;t+=comp)for(let h=0;h<2;h++)for(const x of sides[h])group[at++]=2*((x+sq[t])%p)+h;
          group.sort();let last=-1,A=0,B=0;
          for(const key of group){const r=key>>>1;if(r!==last){last=r;A=0;B=0}if(key&1)B++;else A++;bestA=Math.max(bestA,A);bestB=Math.max(bestB,B);both=Math.max(both,A+B)}
        }
      }
      rows.push([mask,bestA,bestB,both])
    }
    result.push(rows)
  }
  return {support:S,mode,prime:p,D,exact_period:period,period_prime_divisors:divs,phases:Array.from({length:6},(_,j)=>result[mode===1||j%3===0?0:1]),ordered_cells_per_phase:2*D*D};
}
const rows=JSON.parse(source("earlier-triple-projections.json"));
const inputs=JSON.parse(source("earlier-triple-period-inputs.json"));
for(const [i,input] of inputs.entries()){
 for(const mode of [false,true])if(JSON.stringify(recoveredTriple(input,mode))!==JSON.stringify(rows[i]))throw Error("Projection mismatch for "+input[4]);
 process.stdout.write("Verified "+input[4]+"\n");
}
