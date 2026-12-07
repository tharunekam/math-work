'use strict';
const U=179920412317534044n,D=322560000000000000n;
function determinant(A){
  if(!A.length)return 1n;if(A.length===1)return BigInt(A[0][0]);
  let d=0n;for(let j=0;j<A.length;j++)if(A[0][j])d+=(j%2?-1n:1n)*BigInt(A[0][j])*determinant(A.slice(1).map(r=>r.filter((_,k)=>k!==j)));return d;
}
function solve(A,b){
  let den=determinant(A);if(!den)throw Error('singular certificate');
  let num=A.map((_,j)=>determinant(A.map((r,i)=>r.map((x,k)=>k===j?b[i]:x))));
  return den<0n?[num.map(x=>-x),-den]:[num,den];
}

function coarse(star,dense){
  const out=new Map();
  function add(k,row){const a=k.split(',').map(Number),key=a[0]+','+a[4],v=BigInt(row.maximum);if(!out.has(key)||out.get(key)<v)out.set(key,v)}
  for(const [k,r] of Object.entries(star.edgeProfiles))add(k,r);
  for(const d of dense)for(const [k,r] of Object.entries(d.profiles))add(k,r);
  return out;
}
function search(rows,objective){
  const d=objective.length;
  const upper=1000000000000000n;
  const all=[...rows,...objective.map((_,j)=>({a:objective.map((_,k)=>+(j===k)),b:upper,type:'search box'}))];
  let indices=all.slice(rows.length).map((_,i)=>rows.length+i);
  for(let round=0;round<300;round++){
    const S=indices.map(i=>all[i]),m=S.length,n=d+m;
    const T=S.map((r,i)=>[...r.a,...Array.from({length:m},(_,j)=>+(i===j)),Number(r.b)/1e9]);
    const obj=[...objective.map(x=>-x),...Array(m+1).fill(0)];T.push(obj);
    const basis=S.map((_,i)=>d+i);
    let pivots=0;
    while(true){
      const col=obj.findIndex((x,j)=>j<n&&x < -1e-9);if(col<0)break;
      let row=-1,best=Infinity;
      for(let i=0;i<m;i++)if(T[i][col]>1e-10){const r=T[i][n]/T[i][col];if(r<best-1e-9||(Math.abs(r-best)<=1e-9&&(row<0||basis[i]<basis[row]))){row=i;best=r}}
      if(row<0||++pivots>1500)throw Error('cannot select pivot');
      const v=T[row][col];for(let j=0;j<=n;j++)T[row][j]/=v;
      for(let i=0;i<=m;i++)if(i!==row&&T[i][col]){const a=T[i][col];for(let j=0;j<=n;j++)T[i][j]-=a*T[row][j]}
      basis[row]=col;
    }
    const active=[];for(let j=0;j<n;j++)if(!basis.includes(j))active.push(j<d?{a:objective.map((_,i)=>-Number(i===j)),b:0n,type:'nonnegative'}:S[j-d]);
    const A=active.map(r=>r.a),[x,den]=solve(A,active.map(r=>r.b));
    if(x.some(v=>v<0n))throw Error('negative exact optimum');
    let worst=0n,where=-1;
    for(let i=0;i<all.length;i++){const r=all[i],loss=r.a.reduce((z,a,j)=>z+BigInt(a)*x[j],-r.b*den);if(loss>worst){worst=loss;where=i}}
    if(where<0)return {x,den,A,active,rounds:round+1};
    if(indices.includes(where))throw Error('exact basis error');indices.push(where);
  }
  throw Error('too many separating constraints');
}
function optimize(data,table,od,os,refined=null,origin=false,op=0){
  const q=5577889756n,Q=10n**10n,scale=10n**32n;
  const edgeOrigin=origin?0:15,pairOrigin=origin?0:20;
  const rows=data.rows.map(([e,s,p0,p1])=>{
    const k=[e,s].join(','),key=[e,s,p0,p1].join(',');
    const v=(refined?.get(key))??table.get(k)??U;if((s||e>=16)&&!table.has(k))throw Error('previous prices incomplete');
    return {a:[s,e-edgeOrigin,-1,od*(p0-pairOrigin),os*(9*p0-2*p1),...(op?[op*(e*(e-1)/2-p0-p1)]:[])],b:U-v,profile:[e,s,p0,p1]};
  });
  if(op<0)rows.push({a:[-500,0,0,0,0,7290],b:0n,type:"codegree tangent at 5/9"});
  const at=(p,t)=>[21n*p**5n,(35n*p-BigInt(edgeOrigin)*t)*t**4n,-(t**5n),BigInt(od)*(70n*p*p-BigInt(pairOrigin)*t*t)*t**3n,0n,...(op?[BigInt(op)*210n*p*p*t**3n]:[])];
  const w=at(q,Q),v=search(rows,w.map(a=>Number(a)/Number(Q**5n))),{x,den,A}=v;
  const [dual,duald]=solve(A.map((r,i)=>r.map((_,j)=>A[j][i])),w);
  if(dual.some(a=>a<0n))throw Error('invalid dual');
  const residual=p=>at(p,scale).reduce((z,a,i)=>z+a*x[i],(D*p-U*scale)*den*scale**4n);
  if(D*den+35n*x[1]<=140n*x[3]+420n*(x[5]||0n))throw Error('monotonicity requires another argument');
  let lo=0n,hi=scale;while(hi-lo>1n){const mid=(lo+hi)/2n;if(residual(mid)>=0n)hi=mid;else lo=mid}
  if(!(residual(lo)<0n&&residual(hi)>0n))throw Error('root bracket');
  if(9n*lo<=5n*scale)throw Error('root below certified mean range');
  return {codegree_pair_sign:op,edge_origin:edgeOrigin,pair_origin:pairOrigin,disjoint_sign:od,stationarity_sign:os,numerators:x.map(String),denominator:String(den),lower:String(lo),upper:String(hi),scale:String(scale),constraint_count:rows.length,rounds:v.rounds,active:v.active.map(r=>({...r,b:String(r.b)})),dual:dual.map(String),dual_denominator:String(duald),objective:[String(q),String(Q)]};
}
module.exports={coarse,optimize,search};
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n)));
  const table=coarse(read('envelope-3.json'),Array.from({length:8},(_,i)=>read('dense-'+(i+16)+'.json')));
  const data=read('joint-pair-moments.json');
  console.log(JSON.stringify([-1,1].flatMap(x=>[-1,1].map(y=>optimize(data,table,x,y))),null,2));
}
