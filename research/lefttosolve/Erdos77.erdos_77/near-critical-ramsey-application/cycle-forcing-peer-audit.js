'use strict';
function bits(x) {let r=0;while(x){r++;x&=x-1;}return r;}
function cross(e,f){let [a,b]=e, [c,d]=f;return (a<c&&c<b&&b<d)||(c<a&&a<d&&d<b);}
function audit(n) {
 const E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);
 const cycle=Array.from({length:n},(_,i)=>(1<<((i+1)%n))|(1<<((i+n-1)%n)));
 const seeds=Array.from({length:6},()=>[]);for(let v=0;v<(1<<n);v++){let m=bits(v);if(m<6)seeds[m].push(v);}
 const result={orders:n,byErrors:[0,0,0,0,0],forcingCounts:[{},{},{},{},{}],crossing:[0,0,0,0,0],frontierChecks:0};
 function evaluate(S) {
  const t=S.length; result.byErrors[t]++;
  const er=Array(n).fill(0);
  for(const [a,b] of S){er[a]|=1<<b; er[b]|=1<<a;}
  const neigh=cycle.map((m,i)=>m|er[i]), trusted=cycle.map((m,i)=>m&~er[i]), full=(1<<n)-1;
  function closes(black){while(black!==full){let x=black;while(x){const bit=x&-x, i=31-Math.clz32(bit);x-=bit;
      const unknown=neigh[i]&~black;
      if(unknown&&(unknown&(unknown-1))===0&&(unknown&trusted[i]))black|=unknown;}
    if(black===prev)return false;var prev=black;
  }return true;}
  const pairwise=t>=2&&S.every((e,i)=>S.slice(i+1).every(f=>cross(e,f)));
  if(pairwise)result.crossing[t]++;
  let upper=t<=1?2:pairwise?Math.min(t+1,4):t;
  let val=null;for(let b=1;b<=Math.min(n,upper);b++)if(seeds[b].some(closes)){val=b;break;}
  if(val===null)throw Error('bound '+JSON.stringify([n,S]));
  result.forcingCounts[t][val]=(result.forcingCounts[t][val]||0)+1;
  if(pairwise){const [a,b]=S[0];let initial=(1<<a)|(1<<b)|(1<<((a+1)%n))|(1<<((b+1)%n));
    if(!closes(initial))throw Error('frontier '+JSON.stringify([n,S]));result.frontierChecks++;}
 }
 function scan(start,S){evaluate(S);if(S.length===4)return;for(let i=start;i<E.length;i++)scan(i+1,[...S,E[i]]);}
 scan(0,[]);return result;
}
console.log(JSON.stringify([4,5,6,7,8,9].map(audit),null,2));
