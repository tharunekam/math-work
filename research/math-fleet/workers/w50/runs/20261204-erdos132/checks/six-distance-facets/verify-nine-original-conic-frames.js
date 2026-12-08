'use strict';
function verify(families,charts,certs){
  const trim=a=>{while(a.length&&a[a.length-1]===0n)a.pop();return a};
  const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
  const mul=(k,a)=>trim(a.map(q=>BigInt(k)*q)),sub=(a,b)=>add(a,mul(-1,b)),eq=(a,b)=>{if(sub(a,b).length)throw Error('polynomial disagreement')};
  const Z=a=>a.map(BigInt);let coordinates=0,lengths=0,triples=0,pairs=0;
  for(const f of families){
    const c=charts.find(c=>c.idx===f.idx&&!c.vertical),t=certs.find(z=>z.target.idx===f.idx).target;
    if(!c||t.sitePermutation.slice(0,3).join()!==f.triangle.join()||f.base[2]!==1||f.H<=0)throw Error('incorrect frame');
    const [a,b,e,d,g]=f.R[0].map(BigInt),[u,v]=f.base.map(BigInt),D=[a,b,e],G=[2n*a*u+b*v+d,b*u+2n*e*v+g];
    const U=sub(mul(u,D),G),V=sub(mul(v,D),[0n,...G]),Q=Z(c.Q),K=c.K.map(Z);
    eq(Q,mul(f.H,D));
    for(let j=0;j<5;j++){
      const i=t.huePermutation.indexOf(j);
      if(i<0||t.palette[j].join()!==f.K[j].join())throw Error('index mismatch');
      const [x,y,z]=t.palette[j];eq(K[j],add(add(mul(x,U),mul(y,V)),mul(z,D)));lengths++;
    }
    const W=Array.from({length:7},()=>Array(7).fill(-1));let at=0;
    for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){const h=+f.word[at++];if(h<0||h>=5)throw Error('edge');W[i][j]=W[j][i]=h;pairs++;}
    const [o,r,s]=f.triangle,j0=t.huePermutation[0];if(W[o][r]!==j0||W[o][s]!==j0||W[r][s]!==j0)throw Error('anchor scale');triples++;
    const E=(i,j)=>i===j?[]:K[W[i][j]];
    for(let i=0;i<7;i++){const A=sub(add(Q,E(o,i)),E(r,i)),B=sub(add(Q,E(o,i)),E(s,i));eq(Z(c.P[i][0]),sub(mul(2,A),B));eq(Z(c.P[i][1]),sub(mul(2,B),A));coordinates+=2;}
  }
  return {families:families.length,triples,pairs,lengths,coordinates};
}
module.exports=verify;
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
 console.log(JSON.stringify(verify(read('seven-five-family-conics.json'),read('seven-five-conic-stars.json'),read('seven-conic-gram-certificates.json'))));
}
