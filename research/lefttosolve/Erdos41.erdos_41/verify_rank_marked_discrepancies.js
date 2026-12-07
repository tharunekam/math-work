'use strict';
const assert=require('node:assert/strict');
function run(){
 const A=[0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],n=A.length;
 const rows=(r,lo=0)=>{const ans=[];function go(pos,left,sum,rank,mask){if(left===0){ans.push({sum,rank,mask});return}
  for(let i=pos;i+left<=n;i++)go(i+1,left-1,sum+A[i],rank+i+1,mask|(1<<i))}
  go(lo,r,0,0,0);return ans};
 const sums=new Set;for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){let s=A[i]+A[j]+A[k];assert(!sums.has(s));sums.add(s)}
 const orders=[];
 for(let r=3;r<=8;r++){
  const list=rows(r),hist=new Map,spread=new Set;let primitive=0,max=0,best=null,large=0;
  for(const v of list){const bucket=hist.get(v.sum)||[];
   for(const w of bucket)if(!(v.mask&w.mask)){primitive++;const z=Math.abs(v.rank-w.rank);spread.add(z);if(z>=n)large++;
    if(z>max){max=z;best=[w,v]}}
   bucket.push(v);hist.set(v.sum,bucket);
  }
  const witness=best&&best.map(v=>({sites:A.filter((_,i)=>v.mask&(1<<i)),ranks:A.flatMap((_,i)=>v.mask&(1<<i)?[i+1]:[]),sum:v.sum,rank:v.rank}));
  if(witness){assert.equal(witness[0].sum,witness[1].sum);assert.equal(Math.abs(witness[0].rank-witness[1].rank),max)}
  orders.push({r,words:list.length,disjointEqualities:primitive,aboveOneTerminalRank:large,distinctRankDiscrepancies:spread.size,maxRankDiscrepancy:max,witness});
 }
 const F=rows(3,10),shifts=new Map;
 for(const a of F)for(const b of F)if(a.sum>b.sum){let d=a.sum-b.sum,z=shifts.get(d)||[0,0];z[a.mask&b.mask?1:0]++;shifts.set(d,z)}
 return {sites:n,unorderedTriplesIncludingRepeats:sums.size,orders,lateTripleShiftCounts:{positiveShifts:shifts.size,maxOverlappingPairs:Math.max(...Array.from(shifts.values(),v=>v[1])),maxDisjointPairs:Math.max(...Array.from(shifts.values(),v=>v[0]))}};
}
if(typeof module!=='undefined' && module.exports){module.exports=run;if(require.main===module)console.log(JSON.stringify(run(),null,2));}