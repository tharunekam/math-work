'use strict';
function rk(A,p){let a=A.map(r=>r.map(c=>(c%p+p)%p)),m=a.length,n=a[0]?.length||0,r=0,ps=[];for(let j=0;j<n;j++){let i=r;while(i<m&&!a[i][j])i++;if(i===m)continue;[a[r],a[i]]=[a[i],a[r]];let inv=1;while(a[r][j]*inv%p!==1)inv++;a[r]=a[r].map(x=>x*inv%p);for(let l=0;l<m;l++)if(l!==r&&a[l][j]){let q=a[l][j];a[l]=a[l].map((x,t)=>(x-q*a[r][t]+p*p)%p);}ps.push(j);r++;}const K=[];for(let j=0;j<n;j++)if(!ps.includes(j)){let v=Array(n).fill(0);v[j]=1;ps.forEach((c,i)=>v[c]=(p-a[i][j])%p);K.push(v);}return {r,ps,K,rows:a.slice(0,r)};}
function run(){
 const n=17,I=m=>Array.from({length:m},(_,i)=>i),V=I(17),sq=new Set(I(8).map(i=>(i+1)**2%17)),adj=(i,j)=>Number(sq.has((i-j+17)%17));
 const norm=x=>(x%17+17)%17;
 function det(a){const n=a.length;let sign=1,d=1;
  const b=a.map(row=>row.map(norm));for(let j=0;j<n;j++){let k=j;while(k<n&&!b[k][j])k++;if(k===n)return 0;
   if(k!==j){[b[k],b[j]]=[b[j],b[k]];sign=-sign;}let u=1;while(u*b[j][j]%17!==1)u++;d=d*b[j][j]%17;
   for(let i=j+1;i<n;i++){let a=b[i][j]*u%17;for(let t=j+1;t<n;t++)b[i][t]=norm(b[i][t]-a*b[j][t]);}}
  return norm(d*sign);
 }
 const T=I(7),remain=V.slice(7),masks=[107,409,241,434,157,182,484,316,425,341,173,391,307,55,248,357,466,214,155,348,457,482,205,398,121,314,230,339,62,171,364,87,355,271];
 const coeff=masks.map(mask=>{const L=remain.filter((_,j)=>mask>>j&1),R=remain.filter((_,j)=>!(mask>>j&1));
  if(L.length!==5||R.length!==5)throw Error('bad 12-minor');
  const row=I(128).map(m=>{const keep=T.filter((_,j)=>!(m>>j&1)),rs=keep.concat(L),cs=keep.concat(R);
   return det(rs.map(x=>cs.map(y=>x===y?9:adj(x,y))));});
  return row;
 });
 const R=rk(coeff,17),extreme=R.rows.filter(v=>v.filter(x=>x!==0).length===1).map(v=>v.findIndex(x=>x));
 if(extreme.join(',')!=='63,95,111,119,123,125,126,127')throw Error('missing six-site constraint');
 const pol=I(8).map(e=>V.map(x=>{let z=1;for(let k=0;k<e;k++)z=z*x%289;return z;})),A=V.map(i=>V.map(j=>i===j?9:adj(i,j)));
 const Beta=pol.map(u=>pol.map(v=>{let z=0;for(let i=0;i<17;i++)for(let j=0;j<17;j++)z+=u[i]*A[i][j]*v[j];
  if(z%17)throw Error('nonintegral Bockstein');return z/17%17;}));
 const difference=A=>A.slice(1).map((row,i)=>row.slice(1).map((_,j)=>norm(A[i+1][j]-A[i][j+1])));
 const delta=difference(Beta),one=Beta.slice(1).map(r=>r.slice(1)),rankOne=rk(difference(one),17).r;
 const gapRanks=I(16).map(j=>{const a=j+1,E=I(6).map(i=>I(6).map(t=>norm(Beta[i+2][t+2]-a*Beta[i+1][t+2]-a*Beta[i+2][t+1]+a*a*Beta[i+1][t+1])));
   return rk(difference(E),17).r;});
 if(rk(delta,17).r!==6||rankOne!==6||gapRanks.some(g=>g!==4))throw Error('displacement ranks');
 return {field:17,windowSize:7,pivotMasks:masks,reducedCoefficientRank:R.r,pureProductMasks:extreme,
  zerothBockstein:Beta,uniformDisplacement:delta,uniformDisplacementRank:6,oneExceptionDisplacementRank:rankOne,
  twoExceptionDisplacementRanks:gapRanks,minRankAt289:12,lowerBoundOnly:true};
}
console.log(JSON.stringify(run(),null,2));
