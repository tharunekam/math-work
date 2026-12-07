"use strict";
function audit(){
  const pc=x=>{let n=0;while(x){x&=x-1;n++}return n};
  function spaces(m,d){
    let a=new Set([1]);const n=1<<m;
    for(let k=0;k<d;k++){const b=new Set();for(const u of a)for(let x=1;x<n;x++)if(!(u&(1<<x))){
      let v=u;for(let y=0;y<n;y++)if(u&(1<<y))v|=1<<(x^y);b.add(v);
    }a=b;}return [...a].map(x=>x>>>1);
  }
  const out={colorings:0,degreeIdentities:0,pairMomentChecks:0,editChecks:0,spacePairs:0,overlapProbabilities:0};
  function assert(b,msg){if(!b)throw Error(msg)}
  for(const [m,d] of [[2,2],[3,2],[3,3],[4,2],[4,3]]){
    const n=(1<<m)-1,L=(1<<d)-1,den=2**(L-1),S=spaces(m,d),T=1<<n;
    const Nv=S.filter(u=>u&1).length;assert(Nv*n===S.length*L,"incidence");
    const meanSums=Array(n).fill(0),sqSums=Array(n).fill(0),pairExpected=Array(n).fill(0);
    for(const u of S)for(const v of S){
      const r=pc(u&v),union=pc(u|v);
      const jointCount=2**(n-union+(r?1:2));
      out.spacePairs++;
      assert(jointCount*den*den===T*2**Math.max(r-1,0),"joint normalized");out.overlapProbabilities++;
      for(let i=0;i<n;i++)if((u&v)&(1<<i))pairExpected[i]+=jointCount;
    }
    for(let x=0;x<T;x++){
      const mono=S.filter(u=>(x&u)===0||(x&u)===u),deg=Array(n).fill(0);
      for(const u of mono)for(let i=0;i<n;i++)if(u&(1<<i))deg[i]++;
      assert(deg.reduce((a,b)=>a+b,0)===mono.length*L,"degrees");out.degreeIdentities++;out.colorings++;
      for(let i=0;i<n;i++){meanSums[i]+=deg[i];sqSums[i]+=deg[i]**2;}
      if(m<=3||x%997===0){
        const devSq=deg.reduce((s,z)=>s+(z*den-Nv)**2,0);
        for(let e=0;e<T;e++)if(pc(e)<=2){
          let destroyed=0,inc=0;
          for(const u of mono){const y=(x^e)&u;if(y!==0&&y!==u)destroyed++;}
          for(let i=0;i<n;i++)if(e&(1<<i))inc+=deg[i];
          const k=pc(e),diff=destroyed*den-k*Nv;
          assert(destroyed<=inc,"lost flat not hit");assert(diff<=0||diff*diff<=k*devSq,"edit CS");out.editChecks++;
        }
      }
    }
    for(let i=0;i<n;i++){assert(meanSums[i]*den===Nv*T,"mean");assert(sqSums[i]===pairExpected[i],"pair moment");out.pairMomentChecks++;}
  }
  return out;
}
console.log(JSON.stringify(audit()));
