'use strict';
const assert=require('node:assert/strict');
function run(){
 const row=[0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826];
 const b=37,p=113,u=17627,t=b**3;
 assert(3*row.at(-1)<t && 3*(b-1)<p && u%b!==0);
 const A=row.map(a=>{const d=a*u%t;return [d%b,Math.floor(d/b)%b,Math.floor(d/b/b)]});
 const sums=new Set;
 for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){
   const z=A[i].map((x,l)=>(x+A[j][l]+A[k][l])%p);
   const s=z.join(',');assert(!sums.has(s));sums.add(s);
 }
 const inv=Array.from({length:p},(_,i)=>{for(let j=1;j<p;j++)if(i*j%p===1)return j;return 0});
 const mod=a=>(a%p+p)%p;
 function degreeFourRank(points){
   const basis=new Array(15);let rank=0;
   for(const [x,y] of points){
     const row=[];
     for(let n=0;n<=4;n++)for(let i=0;i<=n;i++)row.push(x**i*y**(n-i)%p);
     for(let j=0;j<15;j++){const z=row[j];if(z===0)continue;
       if(!basis[j]){for(let k=j;k<15;k++)row[k]=row[k]*inv[z]%p;basis[j]=row;rank++;break}
       for(let k=j;k<15;k++)row[k]=mod(row[k]-z*basis[j][k]);
     }
     if(rank===15)break;
   }
   return rank;
 }
 const hist={},imageSizes={};let firstTripleNoncollinear=0;
 for(let pivot=0;pivot<3;pivot++){
   const others=[0,1,2].filter(j=>j!==pivot);
   for(let a=0;a<(others[0]>pivot?p:1);a++)for(let c=0;c<(others[1]>pivot?p:1);c++){
     const P=A.map(w=>[mod(w[others[0]]-a*w[pivot]),mod(w[others[1]]-c*w[pivot])]);
     const r=degreeFourRank(P);hist[r]=(hist[r]||0)+1;
     const m=new Set(P.map(z=>z.join(','))).size;imageSizes[m]=(imageSizes[m]||0)+1;
     const [v,w,z]=P; if(mod((w[0]-v[0])*(z[1]-v[1])-(z[0]-v[0])*(w[1]-v[1]))!==0)firstTripleNoncollinear++;
   }
 }
 const directions=p*p+p+1;assert.equal(Object.values(hist).reduce((a,b)=>a+b,0),directions);
 return {base:b,field:p,multiplier:u,sites:row.length,tripleSums:sums.size,directions,degreeFourEvaluationRanks:hist,projectedSizeCounts:imageSizes,firstTripleNoncollinear};
}
if(typeof module!=='undefined' && module.exports){module.exports=run;if(require.main===module)console.log(JSON.stringify(run(),null,2));}