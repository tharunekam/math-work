'use strict';
const polynomialCheck = ()=>{
 const add=(...ps)=>{const r=new Map();for(const p of ps)for(const[k,v]of p)r.set(k,(r.get(k)||0n)+v);for(const[k,v]of r)if(!v)r.delete(k);return r;};
 const scale=(p,c)=>new Map([...p].map(([k,v])=>[k,v*BigInt(c)]));
 const mul=(...ps)=>ps.reduce((a,b)=>{const r=new Map();for(const[x,v]of a)for(const[y,w]of b){const k=[...x].map((c,i)=>+c+(+y[i])).join('');r.set(k,(r.get(k)||0n)+v*w);}return r;},new Map([['000000',1n]]));
 const v=Array.from({length:6},(_,i)=>new Map([[Array.from({length:6},(_,j)=>+(i===j)).join(''),1n]]));
 const [a,b,c,d,e,f]=v;
 const x=add(a,scale(e,-1)),y=add(b,scale(f,-1)),z=add(c,scale(e,-1),scale(f,-1),d),l=add(e,scale(d,-1)),r=add(f,scale(d,-1));
 const det=add(mul(a,b,c),scale(mul(d,e,f),2),scale(mul(a,f,f),-1),scale(mul(b,e,e),-1),scale(mul(c,d,d),-1));
 const rhs=add(mul(x,y,z),mul(x,y,add(d,l,r)),mul(x,z,add(d,r)),mul(y,z,add(d,l)),mul(x,l,add(d,r)),mul(y,r,add(d,l)),mul(z,add(mul(d,l),mul(d,r),mul(l,r))),mul(d,l,r));
 const residual=add(det,scale(rhs,-1));
 if(residual.size)throw Error('nonzero determinant expansion');
 const positive=add(mul(a,b,c),mul(a,b,add(d,e,f)),mul(a,c,add(d,f)),mul(b,c,add(d,e)),mul(a,e,add(d,f)),mul(b,f,add(d,e)),mul(c,add(mul(d,e),mul(d,f),mul(e,f))),mul(d,e,f));
 return {variables:6,identityResidualTerms:residual.size,positiveMonomials:positive.size,allCoefficientsPositive:[...positive.values()].every(x=>x>0n)};
};
const gridCheck = ()=>{
 const points=[];for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++)points.push([x,y]);
 const sd=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
 let multisets=0,distinct=0,sharpFour=0,sharpTriple=0;
 for(let a=0;a<25;a++)for(let b=a;b<25;b++)for(let c=b;c<25;c++)for(let d=c;d<25;d++){
  const p=[points[a],points[b],points[c],points[d]],s=p.map(x=>p.map(y=>sd(x,y))),D=Math.max(...s.flat());
  let nonacute=false;
  for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=j+1;k<4;k++)if(i!==j&&i!==k&&s[i][j]+s[i][k]<=s[j][k])nonacute=true;
  if(!nonacute)throw Error('four-point nonacute regression');
  const spokes=s.map(row=>row.reduce((x,y)=>x+y,0));
  if(Math.min(...spokes)>2*D)throw Error('four-point sum regression');
  let best=-1,outside=-1;
  for(let i=0;i<4;i++){let sum=0;for(let j=0;j<4;j++)for(let k=j+1;k<4;k++)if(j!==i&&k!==i)sum+=s[j][k];if(sum>best){best=sum;outside=i;}}
  if(spokes[outside]>2*D)throw Error('maximal-triangle spoke regression');
  multisets++;distinct+=+(a<b&&b<c&&c<d);sharpFour+=+(Math.min(...spokes)===2*D);sharpTriple+=+(spokes[outside]===2*D);
 }
 return {points:25,multisets,allDistinct:distinct,nonacuteFailures:0,fourSpokeFailures:0,maximalTripleFailures:0,fourSpokeEquality:sharpFour,maximalTripleEquality:sharpTriple};
};
function run(){return {polynomial:polynomialCheck(),grid:gridCheck()};}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));
