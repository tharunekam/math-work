// All unordered intersecting linear triple families containing one fixed intersecting pair.
// Any two distinct intersecting triples have the same type under a permutation of twelve sites.
const triples=[];
for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++)triples.push((1<<i)|(1<<j)|(1<<k));
const pop=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
const a=7,b=25,allowed=triples.filter(t=>pop(a&t)===1&&pop(b&t)===1);
const byRank=Array(14).fill(0),pencils=Array(14).fill(0);
let max=0,example=null,pencilMax=0;
function visit(xs,candidates,common){
 const n=xs.length;byRank[n]++;if(common){pencils[n]++;pencilMax=Math.max(pencilMax,n);}
 if(n>max){max=n;example=xs.slice();}
 for(let i=0;i<candidates.length;i++){const t=candidates[i];
  visit(xs.concat(t),candidates.slice(i+1).filter(u=>pop(u&t)===1),common&t);}
}
visit([a,b],allowed,a&b);
const profiles=[];
for(let n=9;n<=11;n++)for(let fours=0;fours<=n;fours++)for(let fives=0;fives<=n-fours;fives++){
 const threes=n-fours-fives,loss=2*threes+5*fours+9*fives;
 if(loss>23)continue;
 if(threes<8||n===11&&threes!==11)throw Error('budget');
 profiles.push([n,threes,fours,fives,loss]);
}
if(max!==7||pencilMax!==5||allowed.length!==49)throw Error('incorrect sharp maxima');
console.log(JSON.stringify({sites:12,triples:triples.length,fixed_pair:[a,b],candidate_third_triples:allowed.length,
 intersecting_subfamilies:byRank.reduce((a,b)=>a+b),counts_by_rank:byRank.slice(2,8),pencils_by_rank:pencils.slice(2,8),
 maximum_intersecting:max,maximum_pencil:pencilMax,sharp_seven:example,admissible_rank_profiles:profiles}));