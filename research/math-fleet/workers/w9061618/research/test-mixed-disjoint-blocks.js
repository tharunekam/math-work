// All unordered intersecting linear triple families containing one fixed intersecting pair.
// Any two distinct intersecting triples have the same type under a permutation of twelve sites.
const triples=[];
for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++)triples.push((1<<i)|(1<<j)|(1<<k));
const pop=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
const a=7,b=25,allowed=triples.filter(t=>pop(a&t)===1&&pop(b&t)===1);
const byRank=Array(14).fill(0),pencils=Array(14).fill(0);
let max=0,example=null,pencilMax=0,sixCores=0,sevenCores=0,sixSingleFour=0,sixLegalSecond=0,sevenPossibleLarge=0;
const four=Array.from({length:4096},(_,i)=>i).filter(x=>pop(x)===4);
const five=Array.from({length:4096},(_,i)=>i).filter(x=>pop(x)===5);
function visit(xs,candidates,common){
 const n=xs.length;byRank[n]++;if(common){pencils[n]++;pencilMax=Math.max(pencilMax,n);}
 if(n>max){max=n;example=xs.slice();}
 if(n===6){sixCores++;const next=four.filter(b=>xs.every(t=>pop(t&b)===1));sixSingleFour+=next.length;
  for(let i=0;i<next.length;i++)for(let j=i+1;j<next.length;j++)if(pop(next[i]&next[j])===1)sixLegalSecond++;
 }
 if(n===7){sevenCores++;sevenPossibleLarge+=four.concat(five).filter(b=>xs.every(t=>pop(t&b)===1)).length;}
 for(let i=0;i<candidates.length;i++){const t=candidates[i];
  visit(xs.concat(t),candidates.slice(i+1).filter(u=>pop(u&t)===1),common&t);}
}
visit([a,b],allowed,a&b);
const profiles=[];
for(let n=8;n<=11;n++)for(let fours=0;fours<=n;fours++)for(let fives=0;fives<=n-fours;fives++){
 const threes=n-fours-fives,loss=2*threes+5*fours+9*fives;
 if(loss>23)continue;
 if(threes<(n===8?6:8)||n===11&&threes!==11)throw Error('budget');
 profiles.push([n,threes,fours,fives,loss]);
}
if(max!==7||pencilMax!==5||allowed.length!==49)throw Error('incorrect sharp maxima');
const sharpMatching=[1092,2072,2053,529,265,44,644,1034,1184,2816,276];
let matching=0,pairs=0,triplesOfLines=0;
for(let i=0;i<sharpMatching.length;i++){
 if(pop(sharpMatching[i])!==3)throw Error('example block');
 for(let j=i+1;j<sharpMatching.length;j++){
  const a=sharpMatching[i],b=sharpMatching[j];if(pop(a&b)>1)throw Error('example linearity');
  if(a&b)continue;pairs++;matching=Math.max(matching,2);
  for(let k=j+1;k<sharpMatching.length;k++)if(!((a|b)&sharpMatching[k])){triplesOfLines++;matching=3;}
 }
}
if(sixLegalSecond||sevenPossibleLarge||matching!==2)throw Error('additional line or matching');
console.log(JSON.stringify({six_cores:sixCores,seven_cores:sevenCores,transverse_fours_through_six:sixSingleFour,transverse_four_pairs:sixLegalSecond,transverse_four_or_five_through_seven:sevenPossibleLarge,sharp_eleven_matching:{rows:sharpMatching,maximum:matching,disjoint_pairs:pairs,disjoint_triples:triplesOfLines},sites:12,triples:triples.length,fixed_pair:[a,b],candidate_third_triples:allowed.length,
 intersecting_subfamilies:byRank.reduce((a,b)=>a+b),counts_by_rank:byRank.slice(2,8),pencils_by_rank:pencils.slice(2,8),
 maximum_intersecting:max,maximum_pencil:pencilMax,sharp_seven:example,admissible_rank_profiles:profiles}));