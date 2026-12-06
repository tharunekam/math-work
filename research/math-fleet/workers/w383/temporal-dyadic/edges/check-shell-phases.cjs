'use strict';
// Independent full physical rows, explicit trinomial coefficients, and cyclic residue-table prediction.
function run(){
 const U=512, rows=[1n], poly=[1n], bit=(a,i)=>i>=0 && ((a>>BigInt(i))&1n)!==0n;
 for(let s=1;s<3*U;s++){let x=rows[s-1];rows.push((x<<2n)^((x<<1n)|x));}
 for(let d=1;d<2*U;d++){let x=poly[d-1];poly.push(x^(x<<1n)^(x<<2n));}
 const motif=(s,j,left)=>{const l=left?j:2*s-1-j;return bit(rows[s],l)&&bit(rows[s],l+1)};
 function phase(N,t,j,left){const a=j+(left?1:2);let v=0;for(let u=0;u<N;u++)v^=+(motif(t+u,j,left)&&bit(poly[N-1-u],N+t-a));return v}
 function table(rho,t,j,left){
  const a=j+(left?1:2);let y=0;
  for(let v=0;v<rho;v++)if(motif(t+v,j,left)){
   const b=poly[rho-1-v];
   for(let h=(t-a+rho*20)%rho;h<=2*rho-2;h+=rho)y^=+bit(b,h);
  }
  return y;
 }
 const data=[];
 for(const [J,rho] of [[2,2],[3,4],[4,8],[5,8],[6,16],[7,32]]){
  let comparisons=0;
  for(let j=0;j<J;j++)for(const side of [false,true]){
   for(let u=100;u<1024;u++)if(motif(u,j,side)!==motif(u+rho,j,side))throw Error('prefix period');
   for(const N of [128,256,512])for(let t=Math.max(100,rho+J);t<=N-2*rho;t+=3){
    let a=phase(N,t,j,side),b=phase(2*N,t,j,side),d=table(rho,t,j,side);
    if(a!==b||b!==d)throw Error('dyadic scale/torus disagreement');
    comparisons++;
   }
  }
  data.push({J,rho,comparisons});
 }
 return data;
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
