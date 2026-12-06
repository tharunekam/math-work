"use strict";

function testStationaryRows(weights, digitSigns, prefixLength=128) {
  const b=digitSigns[0].length;
  if(b<2||weights.length!==digitSigns.length||
     weights.some(w=>!Number.isSafeInteger(w)||w<=0)||
     digitSigns.some(row=>row.length!==b||row[0]!==1||
                         row.some(x=>x!==1&&x!==-1))) {
    throw Error("invalid stationary digit blocks");
  }
  const R=weights.reduce((a,w)=>a+w,0);
  let P=[1n], prefix=Array(prefixLength+1).fill(0n);
  prefix[0]=1n;
  for(let j=0;j<weights.length;j++) {
    const w=weights[j], signs=digitSigns[j];
    const poly=Array(P.length+w*(b-1)).fill(0n);
    for(let k=0;k<b;k++)for(let z=0;z<P.length;z++) {
      poly[z+w*k]+=BigInt(signs[k])*P[z];
    }
    P=poly;
    let next=prefix.slice();
    for(let k=1;k*w<=prefixLength;k++) {
      let sign=1;
      for(let u=k;u;u=Math.floor(u/b))sign*=signs[u%b];
      for(let n=k*w;n<=prefixLength;n++)next[n]+=BigInt(sign)*prefix[n-k*w];
    }
    prefix=next;
  }
  for(let n=0;n<=prefixLength;n++)if(prefix[n]**2n>1n) {
    return {flat:false,index:String(n),coefficient:String(prefix[n]),method:"direct product"};
  }
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
  let oddLcm=1n, multiplicity=0;
  for(let w of weights) {
    let v=1;
    while(w%2===0){v*=2;w/=2;}
    multiplicity+=v;
    oddLcm=oddLcm/gcd(oddLcm,BigInt(w))*BigInt(w);
  }
  let power=1;
  while(power<multiplicity)power*=2;
  const period=Number(oddLcm)*power;
  if(!Number.isSafeInteger(period))throw Error("period too large for memory");
  const parity=Array(period).fill(0n);
  parity[0]=1n;
  for(const w of weights)for(let n=w;n<period;n++)parity[n]^=parity[n-w];
  function section(Q,d) {
    const result=Array(R).fill(0n);
    for(let i=0;i<R;i++)if(Q[i])for(let j=0;j<P.length;j++)if((i+j)%b===d) {
      result[(i+j-d)/b]+=Q[i]*P[j];
    }
    return result;
  }

  // Primitive fraction-free elimination in the rational row space.
  const basis=new Map();
  function independent(v) {
    for(let j=0;j<v.length;j++) {
      if(!v[j])continue;
      const old=basis.get(j);
      if(old) {
        let g=gcd(v[j],old[j]),a=old[j]/g,c=v[j]/g;
        for(let k=j;k<v.length;k++)v[k]=a*v[k]-c*old[k];
        continue;
      }
      let g=0n;
      for(let k=j;k<v.length;k++)g=gcd(g,v[k]);
      if(v[j]<0n)g=-g;
      for(let k=j;k<v.length;k++)v[k]/=g;
      basis.set(j,v);
      return true;
    }
    return false;
  }
  const Q0=Array(R).fill(0n);Q0[0]=1n;
  const queue=[{Q:Q0,p:parity,base:1n,n:0n}];
  for(let q=0;q<queue.length;q++) {
    const {Q,p,base,n}=queue[q];
    if(Q[0]**2n!==p[0])return {
      flat:false,index:String(n),coefficient:String(Q[0]),method:"square and parity"
    };
    const v=[];
    for(let i=0;i<R;i++)for(let j=i;j<R;j++)v.push(Q[i]*Q[j]);
    if(!independent(v.concat(p)))continue;
    for(let d=0;d<b;d++)queue.push({
      Q:section(Q,d), p:p.map((_,j)=>p[(b*j+d)%period]),
      n:n+base*BigInt(d),base:base*BigInt(b)
    });
  }
  return {flat:true,method:"square and parity",base:b,weights,period,
          independentStates:basis.size,examined:queue.length};
}

if(typeof module!=="undefined") {
  module.exports={testStationaryRows};
  if(require.main===module) {
    const fs=require("node:fs");
    if(process.argv[2]) {
      const j=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
      console.log(JSON.stringify(testStationaryRows(j.weights,j.digitSigns,j.prefixLength),null,2));
    }else {
      const positive=testStationaryRows([1,2,4,8],[[1,-1],[1,1],[1,1],[1,1]],0);
      const negative=testStationaryRows([1,2],[[1,1],[1,1]],0);
      console.log(JSON.stringify({positive,negative},null,2));
    }
  }
}
