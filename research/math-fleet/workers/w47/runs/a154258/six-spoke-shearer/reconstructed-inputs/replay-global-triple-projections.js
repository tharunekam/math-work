"use strict";
const fs=require("node:fs"),path=require("node:path");
function globalProjection(input, moduli=[1048576,1048573]) {
  const S=input.S,mode=input.mode,p=BigInt(input.prime),D=S.reduce((t,q)=>t*q,1),period=2*mode*D;
  const F=[0n,1n];for(let i=2;i<=6*D+1;i++)F.push((F[i-2]+F[i-1])%p);
  const periodAt=t=>F[t]===0n&&F[t+1]===1n;
  if(!periodAt(period)||[2,...mode===3?[3]:[],...S].some(q=>periodAt(period/q)))throw Error("period mismatch");
  const cmp=(a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0;
  const sides=new Map();
  for(let t=0;t<D;t++)for(let h=0;h<2;h++){
    const v=F[6*t+2+2*h],ct=sides.get(v)||[0,0];ct[h]++;sides.set(v,ct);
  }
  const xs=Array.from(sides,([v,c])=>[v,...c]).sort(cmp);
  const phaseMaps=Array.from({length:6},(_,j)=>{
    const c=new Map();for(let t=0;t<D;t++){const v=F[6*t+j]**2n%p;c.set(v,(c.get(v)||0)+1);}
    return Array.from(c).sort(cmp);
  });
  function shiftBetween(a,b){
    if(a.length!==b.length)return null;
    const lookup=new Map(b),source=a[0];
    for(let i=0;i<b.length;i++){
      if(b[i][1]!==source[1])continue;
      const shift=(b[i][0]-source[0]+p)%p;
      if(a.every(([v,n])=>lookup.get((v+shift)%p)===n))return String(shift);
    }
    return null;
  }
  const candidates=[],phases=[];let work=0;
  for(let j=0;j<6;j++){
    let rep=j,shift="0";for(const u of candidates){const s=shiftBetween(phaseMaps[u],phaseMaps[j]);if(s!==null){rep=u;shift=s;break}}
    if(rep!==j){phases.push({representative:rep,shift,bounds:phases[rep].bounds});continue}
    candidates.push(j);
    const ys=phaseMaps[j],wrap=ys.map(([y])=>{let lo=0,hi=xs.length;
      while(lo<hi){const m=(lo+hi)>>>1;if(xs[m][0]+y<p)lo=m+1;else hi=m}return lo});
    const summaries=[];
    for(const M of moduli){
      if(!Number.isInteger(M)||M<2||M>16777216)throw Error("unsupported bucket count");
      const m=BigInt(M),nm=Number(p%m),xx=xs.map(x=>Number(x[0]%m));
      const A=new Uint32Array(M),B=new Uint32Array(M);
      for(let i=0;i<ys.length;i++){
        const y=Number(ys[i][0]%m),mu=ys[i][1],cut=wrap[i];
        for(let k=0;k<xs.length;k++){
          let key=xx[k]+y-(k<cut?0:nm);
          if(key>=M)key-=M;if(key<0)key+=M;
          A[key]+=mu*xs[k][1];B[key]+=mu*xs[k][2];
        }
      }
      let left=0,right=0,both=0,sumA=0,sumB=0;
      for(let k=0;k<M;k++){left=Math.max(left,A[k]);right=Math.max(right,B[k]);both=Math.max(both,A[k]+B[k]);sumA+=A[k];sumB+=B[k]}
      if(sumA!==D*D||sumB!==D*D)throw Error("incorrect bucket mass");
      summaries.push([M,left,right,both]);work+=ys.length*xs.length;
    }
    const bounds=[1,2,3].map(k=>Math.min(...summaries.map(s=>s[k])));
    phases.push({representative:rep,shift,bounds,summaries});
  }
  return {support:S,mode,prime:input.prime,period,moduli,representatives:candidates,phases,weighted_pairs:work};
}
module.exports={globalProjection};
if(require.main===module){for(const file of process.argv.slice(2))for(const row of JSON.parse(fs.readFileSync(path.resolve(file),"utf8"))){const got=globalProjection({S:row.support,mode:row.mode,prime:row.prime},row.moduli);if(JSON.stringify(got)!==JSON.stringify(row))throw Error("projection mismatch "+row.prime);console.log(row.prime+" "+JSON.stringify(row.phases.map(x=>x.bounds)));}}
