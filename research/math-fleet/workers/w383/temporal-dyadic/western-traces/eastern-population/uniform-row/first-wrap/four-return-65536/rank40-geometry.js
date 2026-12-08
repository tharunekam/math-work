'use strict';
function geometry(screen) {
 const R=screen.residues,P=2**screen.rank,set=new Set(R),s=R.length;
 const two=R.concat(R.map(x=>x+P)),spans=[];
 for(let k=2;k<=Math.min(12,s);k++) {
  let best=Infinity,start;
  for(let i=0;i<s;i++){const n=2*(two[i+k-1]-two[i]);if(n<best){best=n;start=R[i];}}
  spans.push({number_of_distinct_agreements:k,minimum_circumference_span:best,starting_half_phase:start});
 }
 const D=new Set();for(const a of R)for(const b of R)D.add((b-a+P)%P);
 const atLeast=Array(34).fill(null);
 function v2(x){let v=0;while(x&&x%2===0){v++;x/=2;}return v;}
 for(const delta of D){
  if(!delta)continue;
  const val=v2(delta);
  for(const a of R){let j=1,b=a;
   while(j<33){b=(b+delta)%P;if(!set.has(b))break;j++;}
   for(let k=2;k<=j;k++)atLeast[k]=Math.min(atLeast[k]??screen.rank,val);
  }
 }
 for(let j=2;j<=33;j++)if(atLeast[j]===null)atLeast[j]=screen.rank;
 return {rank:screen.rank,phases:s,spans,distinct_half_size_difference_residues:D.size,
    minimum_v2_half_spacing_for_progressions_of_lengths_2_through_33:atLeast.slice(2)};
}
if(typeof module!=='undefined'&&require.main===module){
 const r=JSON.parse(require('node:fs').readFileSync(process.argv[2],'utf8'));
 console.log(JSON.stringify(geometry(r.results.at(-1)),null,2));
}
