'use strict';
const N=179920412317534044n,D=322560000000000000n,scale=10n**32n;
const sizes=[105,70,105,21],powers=[12,9,8,5];
function determinant(A){
  if(!A.length)return 1n;if(A.length===1)return BigInt(A[0][0]);
  let d=0n;for(let j=0;j<A.length;j++)if(A[0][j])d+=(j%2?-1n:1n)*BigInt(A[0][j])*determinant(A.slice(1).map(r=>r.filter((_,k)=>k!==j)));return d;
}
function solve(A,b){
  let den=determinant(A);if(!den)throw Error('singular certificate');
  let num=A.map((_,j)=>determinant(A.map((r,i)=>r.map((x,k)=>k===j?b[i]:x))));
  return den<0n?[num.map(x=>-x),-den]:[num,den];
}
function merge(inputs){
  const profiles={};
  for(const input of inputs)for(const [k,row] of Object.entries(input.profiles)){
    const old=profiles[k];
    if(old&&(old.maximum!==row.maximum||old.labelled_unmarked!==row.labelled_unmarked))throw Error('distinct marked enumerations disagree: '+k);
    profiles[k]=row;
  }return profiles;
}
function optimize(profiles,keep,anchor=null){
  const affine=anchor!==null;
  const coord=(k,j)=>{const v=k.split(',').map(Number);return j===5?-1:j===4?v[0]-anchor:v[j+Number(affine)]};
  const objectiveAt=(p,j)=>j===5?-1:j===4?35*p-anchor:sizes[j]*p**powers[j];
  const rows=Object.entries(profiles).map(([k,r])=>({a:keep.map(j=>coord(k,j)),b:N-BigInt(r.maximum),mask:r.witness}));
  const d=keep.length,m=rows.length,n=m+d;
  const T=rows.map((r,i)=>[...r.a,...Array.from({length:m},(_,j)=>+(j===i)),Number(r.b)/1e9]);
  const obj=[...keep.map(j=>-objectiveAt(0.5577889756,j)),...Array(m+1).fill(0)];T.push(obj);
  const basis=Array.from({length:m},(_,i)=>d+i);let pivots=0;
  while(true){
    const col=obj.findIndex((v,j)=>j<n&&v < -1e-10);if(col<0)break;
    let row=-1,ratio=Infinity;
    for(let i=0;i<m;i++)if(T[i][col]>1e-11){const q=T[i][n]/T[i][col];
      if(q<ratio-1e-9||(Math.abs(q-ratio)<1e-9&&(row<0||basis[i]<basis[row]))){row=i;ratio=q}}
    if(row<0||++pivots>2000)throw Error('LP search failed');
    const v=T[row][col];for(let j=0;j<=n;j++)T[row][j]/=v;
    for(let i=0;i<=m;i++)if(i!==row){const a=T[i][col];if(a)for(let j=0;j<=n;j++)T[i][j]-=a*T[row][j]}
    basis[row]=col;
  }
  const active=[];for(let i=0;i<n;i++)if(!basis.includes(i))active.push(i<d?
    {a:keep.map((_,j)=>-Number(j===i)),b:0n,mask:null}:rows[i-d]);
  if(active.length!==d)throw Error('invalid basis');
  const A=active.map(r=>r.a),[x,den]=solve(A,active.map(r=>r.b));
  if(x.some(a=>a<0n)||rows.some(r=>r.a.reduce((p,a,i)=>p+BigInt(a)*x[i],0n)>r.b*den))throw Error('infeasible exact point');
  const q=5577889756n,S=10n**10n;
  const w=keep.map(j=>j===5?-(S**12n):j===4?(35n*q-BigInt(anchor)*S)*S**11n:BigInt(sizes[j])*q**BigInt(powers[j])*S**BigInt(12-powers[j]));
  const [dual,dualDen]=solve(A.map((r,i)=>r.map((_,j)=>A[j][i])),w);
  if(dual.some(t=>t<0n))throw Error('invalid dual');
  function residual(v){
    return (D*v-N*scale)*den*scale**11n+keep.reduce((z,j,i)=>z+(j===5?-x[i]*scale**12n:j===4?x[i]*(35n*v-BigInt(anchor)*scale)*scale**11n:x[i]*BigInt(sizes[j])*v**BigInt(powers[j])*scale**BigInt(12-powers[j])),0n);
  }
  let lo=0n,hi=scale;while(hi-lo>1n){const mid=(lo+hi)/2n;if(residual(mid)>=0n)hi=mid;else lo=mid}
  if(!(residual(lo)<0n&&residual(hi)>0n))throw Error('root not strictly bracketed');
  return {indices:keep,...(affine?{edge_anchor:anchor}:{}),powers:keep.map(j=>j===5?0:j===4?1:powers[j]),partitions:keep.map(j=>j===5?-1:j===4?35:sizes[j]),numerators:x.map(String),denominator:String(den),
    active:active.map(r=>({a:r.a,b:String(r.b),mask:r.mask})),objective_rational:[String(q),String(S)],
    dual_numerators:dual.map(String),dual_denominator:String(dualDen),pivots,constraints:rows.length,lower:String(lo),upper:String(hi),scale:String(scale)};
}
module.exports={merge,optimize};
if(require.main===module){const fs=require('node:fs'),args=process.argv.slice(2).map(p=>JSON.parse(fs.readFileSync(p,'utf8')));
console.log(JSON.stringify(optimize(merge(args),args.map(r=>r.j)),null,2))}
