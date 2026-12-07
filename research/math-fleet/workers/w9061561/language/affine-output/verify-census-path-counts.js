// Count every inverse path by propagating counts on the ten possible digits.
// This independently verifies the candidate counts in the coefficient census.
"use strict";
function pathsForIndex(index) {
  const s=index.map((x,i)=>BigInt(x)*10n**BigInt(i));
  const q=Array(2*s.length-1).fill(0n);
  for(let i=0;i<s.length;i++) {
    q[i]+=s[i];
    for(let j=0;j<s.length;j++) q[i+j]+=s[i]*s[j];
  }
  const words=q.reverse().map(a=>String(a/2n));
  let at=Array(10).fill(1n);
  at[0]=0n;
  for(const word of words) {
    for(const char of word) {
      const g=Number(char);
      if(!g) continue;
      const next=Array(10).fill(0n);
      for(let i=0;i<10;i++) {
        if(i>=g) next[i-g]+=at[i];
        if(i+g<10) next[i+g]+=at[i];
      }
      at=next;
    }
  }
  return at.reduce((a,b)=>a+b,0n);
}

function countBox(d,max,leads) {
  let paths=0n, peak=0n, checked=0;
  for(const hi of leads) for(let n=0;n<(max+1)**d;n++) {
    let z=n;const s=Array(d);
    for(let i=0;i<d;i++){s[i]=z%(max+1);z=Math.floor(z/(max+1));}
    s.push(hi);
    const total=pathsForIndex(s);
    paths+=total;if(total>peak)peak=total;checked++;
  }
  return {degree:d, checked, paths:String(paths), maximum_paths:String(peak)};
}

const reports=[];
for(let d=1;d<=8;d++)reports.push(countBox(d,2,[1,2]));
const cubics=countBox(3,9,[4,8,12]);
console.log(JSON.stringify({ternary:reports,cubics},null,2));
