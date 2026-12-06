'use strict';
const {anchored}=require('./anchored-second-minors');
const {allFirstMinors}=require('./all-first-minors');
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


// Compute outward bounds on all scaled second cofactors and each row-swap range.
function verify(n) {
  if(!Number.isInteger(n)||n<3)throw Error('order at least three required');
  const exact=allFirstMinors(n),A=approximate(n),N=BigInt(n),scale=1000000000n,
    err=1000001n**4n,base=1000000n**4n,one=1000000000n;
  const pairs=[],index=Array.from({length:n},()=>Array(n));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){index[i][j]=index[j][i]=pairs.length;pairs.push([i,j]);}
  // Conditioning on one row and one column, the other two omissions can occur in
  // either order along the path. Transpose and simultaneous reversal preserve D.
  const table=Array.from({length:pairs.length},()=>Array(pairs.length));
  let anchors=0,computed=0;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    const requested=(k,l)=>k>i&&l>j&&table[index[i][k]][index[j][l]]===undefined;
    let needed=false;for(let k=i+1;k<n&&!needed;k++)for(let l=j+1;l<n;l++)if(requested(k,l)){needed=true;break;}
    if(!needed)continue;
    const {P,C}=anchored(n,i,j,requested);anchors++;
    if(P!==exact.C[i][j])throw Error('anchor permanent mismatch');
    for(let k=i+1;k<n;k++)for(let l=j+1;l<n;l++)if(C[k][l]!==undefined){
      let val=C[k][l];if(val<0n)throw Error('negative minor');computed++;
      const u=index[i][k],v=index[j][l],w=index[n-1-i][n-1-k],x=index[n-1-j][n-1-l];
      for(const [p,q] of [[u,v],[v,u],[w,x],[x,w]]){
        if(table[p][q]!==undefined&&table[p][q]!==val)throw Error('symmetry failure');
        table[p][q]=val;
      }
    }
  }
  let laplace=0;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let k=0;k<n;k++)if(k!==i){
    let t=0n;for(let l=0;l<n;l++)if(l!==j)t+=BigInt(Math.abs(k-l))*table[index[i][k]][index[j][l]];
    if(t!==exact.C[i][j])throw Error('second Laplace failed');laplace++;
  }
  const numScale=N**4n*scale**4n*one,L=Array.from({length:n},()=>Array(pairs.length)),
        U=Array.from({length:n},()=>Array(pairs.length));
  let maxDeviation=0n,degSite=[],range=0n,rangeSite=[];
  for(let u=0;u<pairs.length;u++)for(let v=0;v<pairs.length;v++){
    const [i,k]=pairs[u],[j,l]=pairs[v],num=table[u][v]*numScale,den=exact.P*A[i]*A[k]*A[j]*A[l];
    const dl=den*err,du=den*base,lo=num*base/dl,hi=(num*err+du-1n)/du;
    for(const d of [N*(hi-one),N*(one-lo)])if(d>maxDeviation){maxDeviation=d;degSite=[i,k,j,l];}
    for(const t of [i,k]){if(L[t][v]===undefined||lo<L[t][v])L[t][v]=lo;
      if(U[t][v]===undefined||hi>U[t][v])U[t][v]=hi;}
  }
  for(let i=0;i<n;i++)for(let v=0;v<pairs.length;v++){
    const r=(N*(U[i][v]-L[i][v])+1n)/2n;
    if(r>range){range=r;rangeSite=[i,...pairs[v]];}}
  return {order:n,permanent:String(exact.P),secondMinors:pairs.length**2,anchors,computed,
    laplaceChecks:laplace,units:String(one),K2upper:String(maxDeviation),halfRange2Upper:String(range),
    deviationSite:degSite,rangeFixedRowAndColumns:rangeSite};
}
module.exports={verify};
if(require.main===module){const rows=[];for(let n=+process.argv[2];n<=+(process.argv[3]||process.argv[2]);n++)rows.push(verify(n));console.log(JSON.stringify(rows,null,2));}
