"use strict";
// Second proof at unshifted degree 43. Exhaust every labelled four-state
// transition table, including unreachable and equivalent states. A first
// row with fewer states occurs by adding unused states. Exact integer log
// coefficients obey |u_n| <= 2^n-1 by induction, safely through n=43.
function census(mode){
 const N=43,words=new Set(),states=new Uint8Array(N+1),T=new Uint8Array(8);
 for(let t=0;t<65536;t++){
  for(let i=0;i<8;i++)T[i]=(t>>2*i)&3;
  if(mode==='MSD'){states[1]=0;for(let n=2;n<=N;n++)states[n]=T[2*states[n>>1]+(n&1)];}
  else if(mode==='LSD'){for(let n=1;n<=N;n++){let k=n,s=0;while(k){s=T[2*s+(k&1)];k>>=1;}states[n]=s;}}
  else throw Error('incorrect order');
  // Four indicator words allow the 16 output labellings to be formed by
  // ordinary integer addition (their binary bit supports are disjoint).
  const c=[0,0,0,0];for(let n=1;n<=N;n++)c[states[n]]+=2**(N-n);
  for(let mask=0;mask<16;mask++){let w=0;for(let i=0;i<4;i++)if(mask>>i&1)w+=c[i];words.add(w);}
 }
 const odd=new Uint8Array(N+1);odd[0]=1;for(let k=1;k<=9;k++)for(let n=k;n<=N;n++)odd[n]^=odd[n-k];
 const test=Array.from({length:N+1},(_,i)=>i%2&&i%3&&i%5&&i%7),raw=new Int8Array(N+1),a=new Int8Array(N+1),U=new Float64Array(N+1),V=new Float64Array(N+1);
 let visits=0,high=0,positive43=0,possible42=0;const examples=[];
 for(let w of words){
  let value=w;for(let n=N;n>=1;n--){raw[n]=value%2?-1:1;value=Math.floor(value/2);}
  for(let n=1;n<=N;n++){let x=n*raw[n];for(let j=1;j<n;j++)x-=raw[j]*U[n-j];U[n]=x;}
  let reach=0;
  function visit(n){visits++;let drift=0;for(let j=1;j<n;j++)drift-=a[j]*V[n-j];
   for(let x=odd[n]?-1:0;x<=(odd[n]?1:0);x+=2){a[n]=x;V[n]=drift+n*x;if(test[n]&&U[n]!==V[n])continue;reach=Math.max(reach,n);if(n<N)visit(n+1);}
  }
  visit(1);high=Math.max(high,reach);if(reach>=42){possible42++;if(examples.length<4)examples.push(Array.from(raw.slice(1),v=>v===1?'+':'-').join(''));}if(reach===N)positive43++;
 }
 return {mode,labelledTables:65536,labellings:1048576,uniqueRawWords:words.size,visits,high,possible42,positive43,examples};
}
module.exports={census};
if(require.main===module)console.log(JSON.stringify(['MSD','LSD'].map(census),null,2));