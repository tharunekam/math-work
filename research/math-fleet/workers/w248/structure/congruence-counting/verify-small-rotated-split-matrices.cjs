'use strict';
function verifySmall(z){
 const expected=new Map(z.byLevel),R=z.radius,minSplit=z.minimumSplit;let tested=0,cases=0;
 for(let n=z.minimumLevel;n<=z.height+1;n++){
  const mod=v=>(v%n+n)%n,key=M=>{const r=M.map(mod),s=r.map(x=>mod(-x));return r.join()<s.join()?r.join():s.join();};
  const I=[1,0,0,1],dist=new Map([[key(I),0]]);let v=[I];
  for(let d=1;d<=R;d++){const next=[];for(const [a,b,c,e] of v)for(const y of [[b,-a,e,-c],[a,a+b,c,c+e],[a,b-a,c,e-c]]){
   const u=y.map(mod),s=key(u);if(!dist.has(s)){dist.set(s,d);next.push(u);}}
   v=next;
  }
  const rows=[];
  for(let k=minSplit;200*k<=93*n;k++)for(let j=k;j<=k+1&&200*j<=93*n;j++)for(const same of [0,1]){
   let best=Infinity;for(const [i,h] of [[k,j],[j,k]]){const g=same?h:-h;best=Math.min(best,dist.get(key([-i,-1-i*g,1,g]))??Infinity);}
   tested++;if(best<=R)rows.push([k,j,same,best]);
  }
  cases+=rows.length;if(JSON.stringify(expected.get(n)||[])!==JSON.stringify(rows))throw Error('direct rotation distance '+n);
 }return {tested,physicalCases:cases};
}
if(require.main===module)console.log(JSON.stringify(verifySmall(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8')))));module.exports={verifySmall};
