import {verifyCovariants} from './covariants.mjs';

const cases=[
  [-64,[-288,-426,-306,-852,-288],64],
  [-27,[-7,-132,-60,-36,-127],2],
  [-54,[148,-160,-432,392,-211],4],
];
const evaluate=(c,s,t)=>c.reduce((sum,x,i)=>sum+BigInt(x)*s**BigInt(4-i)*t**BigInt(i),0n);
const residue=x=>Number((x%8n+8n)%8n);
const out=[];
for(const [j,F,norm] of cases){
  const {G,B,normSquare,quarticSquare}=verifyCovariants(8782,j,F);
  const scale=BigInt(norm),k=6n*BigInt(j)/scale,g=G.map(x=>BigInt(x)/scale);
  if(B!=='1'||k*scale!==6n*BigInt(j)||G.some((x,i)=>g[i]*scale!==BigInt(x)))throw Error('wrong chart scaling');
  const hits=Array(8).fill(0);let primitive=0;
  for(let s=0n;s<8n;s++)for(let t=0n;t<8n;t++){
    if(s%2n===0n && t%2n===0n)continue;
    primitive++;
    const f=evaluate(F,s,t), v=evaluate(g,s,t);
    if(j===-27 && ![0,1,4].includes(residue(f)))continue;
    for(let z=1n;z<8n;z+=2n)hits[residue(v+k*z*f)]++;
  }
  if(hits[0])throw Error('surviving primitive class');
  out.push({j,F,G,B,normSquare,quarticSquare,prime:2,scale:String(scale),k:String(k),primitive,oddZ:4,normalizedResidueCounts:hits});
}
console.log(JSON.stringify(out,null,2));
