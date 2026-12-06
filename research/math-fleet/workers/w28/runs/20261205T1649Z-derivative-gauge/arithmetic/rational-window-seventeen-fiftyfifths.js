'use strict';
// Exact limiting dyad feasibility in the ordered variables (s,kappa,rho,mu).
const inequalities=[
 [[4,0,0,0],1], [[-3,0,0,0],-1],
 [[0,1,0,0],0], [[0,0,1,0],0], [[0,0,0,1],0],
 [[4,-1,-1,-2],1], [[3,-1,1,1],1],
 [[7,-2,-2,-3],2], [[31,-9,-9,-5],9]
].map(([row,rhs])=>[row.map(BigInt),BigInt(rhs)]);
function det(M) {
 if(M.length===1)return M[0][0];
 let v=0n;
 for(let j=0;j<M.length;j++)v+=(j%2?-1n:1n)*M[0][j]*det(M.slice(1).map(r=>r.filter((_,i)=>i!==j)));
 return v;
}
function gcd(x,y){x=x<0n?-x:x;while(y)[x,y]=[y,x%y];return x;}
function frac(n,d){const g=gcd(n,d);return String(n/g)+'/'+String(d/g);}
function verify() {
 const vertices=new Map();let systems=0;
 for(let a=0;a<inequalities.length;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++) {
   systems++;
   const tight=[a,b,c,d].map(i=>inequalities[i]),A=tight.map(x=>x[0]);
   let den=det(A);if(!den)continue;
   let nums=[0,1,2,3].map(j=>det(A.map((r,i)=>r.map((v,k)=>k===j?tight[i][1]:v))));
   if(den<0n){den=-den;nums=nums.map(x=>-x);}
   if(inequalities.some(([r,y])=>r.reduce((a,v,i)=>a+v*nums[i],0n)<den*y))continue;
   const key=nums.map(x=>frac(x,den)).join(' ');
   vertices.set(key,{nums,den});
 }
 let best=null;
 for(const v of vertices.values())if(!best||v.nums[0]*best.den<best.nums[0]*v.den)best=v;
 if(!best||55n*best.nums[0]!==17n*best.den)throw Error('threshold');
 const min=Array.from(vertices).filter(([,v])=>55n*v.nums[0]===17n*v.den).map(([k])=>k);
 return {variables:['s','kappa','rho','mu'],systems,vertices:vertices.size,minimumS:'17/55',minimizers:min,
   scope:'Limiting linear inequalities only; analytic counting arguments are in the manuscript'};
}
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
