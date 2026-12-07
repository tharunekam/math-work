'use strict';
const fs=require('node:fs');
const path=require('node:path');
const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),'utf8'));
const {geometry}=require('./traces.cjs');
function validateModels(models){const repetitions=[];for(const L of models){const ps=new Set;for(const l of L){if(l.length!==3||new Set(l).size!==3||l.some(x=>!Number.isInteger(x)||x<0||x>=13))throw Error('malformed model');for(let i=0;i<3;i++)for(let j=0;j<i;j++){let k=[l[i],l[j]].sort((a,b)=>a-b).join(',');if(ps.has(k))throw Error('repeated pair');ps.add(k);}}if(L.length!==26||ps.size!==78)throw Error('incomplete model');let n=0;for(let a=0;a<26;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++){const t=new Uint8Array(13);for(const i of [a,b,c,d])for(const v of L[i])t[v]++;if([...t].every(x=>x===0||x===2))n++;}repetitions.push(n);}if(models.length!==2||repetitions[0]===repetitions[1])throw Error('expected both nonisomorphic designs');return repetitions;}

function unpack(hex,p,dimension){
  const digits=p===3?5:3,values=[];
  if(hex.length!==2*Math.ceil(dimension/digits))throw Error('invalid certificate length');
  for(let i=0;i<hex.length;i+=2){
    let v=parseInt(hex.slice(i,i+2),16);if(!(v<p**digits))throw Error('invalid coefficient');
    for(let j=0;j<digits;j++){values.push(v%p);v=Math.floor(v/p);}
  }
  return values.slice(0,dimension);
}

function verifyCertificates(D,proofs) {
  const n=22**3,words=Math.ceil(n/32),seen=new Uint32Array(words);
  const live=Array.from({length:D.cols.length},()=>new Uint32Array(words));
  const possibilities=Array.from({length:n},(_,k)=>[Math.floor(k/484),Math.floor(k/22)%22,k%22]);
  for(let i=0;i<D.cols.length;i++){
    const required=D.cols[i].restrictions;
    for(let k=0;k<n;k++)if(required.every((t,j)=>t<0||D.factors[possibilities[k][j]][t]))
      live[i][k>>5]|=1<<(k%32);
  }
  const checkProjection=(w,k,p)=>{
    let sum=0;
    for(let j=0;j<D.pairs.length;j++){
      const e=D.pairLocal[j],value=e?12*D.factors[possibilities[k][e[0]]][e[1]]:4;
      sum+=w[j]*value;
    }
    if(sum%p!==1)throw Error('wrong pairing with required target');
  };
  for(const [k,hex] of proofs.three){
    const w=unpack(hex,3,300),fails=new Uint32Array(words);
    checkProjection(w,k,3);
    for(let i=0;i<D.cols.length;i++)if(D.cols[i].coordinates.reduce((s,j)=>s+w[j],0)%3)
      for(let t=0;t<words;t++)fails[t]|=live[i][t];
    if((fails[k>>5]>>>(k%32))&1)throw Error('witness misses its seed case');
    for(let t=0;t<words;t++)seen[t]|=~fails[t];
  }
  const unresolved=possibilities.flatMap((_,k)=>(seen[k>>5]>>>(k%32))&1?[]:[k]);
  if(JSON.stringify(unresolved)!==JSON.stringify(proofs.five.map(q=>q[0])))throw Error('case coverage');
  for(const [k,hex] of proofs.five){
    const w=unpack(hex,5,300);
    checkProjection(w,k,5);
    for(let i=0;i<D.cols.length;i++)if((live[i][k>>5]>>>(k%32))&1)
      if(D.cols[i].coordinates.reduce((s,j)=>s+w[j],0)%5)throw Error('bad mod-five certificate');
  }
  return {cases:n,traceMasks:D.cols.length,mod3Certificates:proofs.three.length,requireMod5:unresolved};
}

const models=read('models.json');
const pasches=validateModels(models);
const files=read('certificates/manifest.json');
for(let c=0;c<2;c++){
  const chunks=files[c].map(read),p={three:chunks.flatMap(q=>q.three),five:chunks.flatMap(q=>q.five)};
  console.log(JSON.stringify({core:c,pasches:pasches[c],...verifyCertificates(geometry(models,c),p)}));
}
