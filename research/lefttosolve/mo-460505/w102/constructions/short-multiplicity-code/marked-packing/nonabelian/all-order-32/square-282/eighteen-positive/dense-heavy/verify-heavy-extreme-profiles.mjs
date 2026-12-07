function ceiling(x,y){ return Math.floor((x+y-1)/y); }
const profiles=[];
for(let a=0;a<=1;a++) for(let l=0;l<=13;l++) for(let e=0;e<=1;e++){
  if(13-l<5-a || (4*a+l)%3) continue;
  const total=8+(4*a+l)/3+4*e;
  for(let p=12;p<=17;p++) {
    const q=total-p;
    if(q<0 || (e===0 && q!==0) || total>17) continue;
    if(a===0 && p!==12) continue;
    if(a===1 && p<12+ceiling(2+l,2)) continue;
    profiles.push([a,l,e,p,q]);
  }
}
const target=[[0,0,1,12,0],[0,3,1,12,1],[0,6,1,12,2],[1,2,1,14,0]];
if(JSON.stringify(target)!==JSON.stringify(profiles)) throw Error('sixteen-heavy flag census');
for(let s=4;s<=26;s++) {
  const introductions=9*s-26;
  if(s===4 && introductions<=s*(s-1)/2) throw Error('small-defect bound');
  if(s===5 && introductions!==19) throw Error('large-defect bound');
}
console.log(JSON.stringify({columns:['maxima','lights','pivot','nonpivot_hosts','pivot_hosts'],profiles}));
