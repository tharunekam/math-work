"use strict";
function audit(){
  function assert(x,msg){if(!x)throw Error(msg)}
  function rank(rows){const b=Array(32).fill(0);let r=0;for(let x of rows){while(x){const i=31-Math.clz32(x);if(b[i])x^=b[i];else{b[i]=x;r++;break}}}return r}
  function relationGap(X,n){const reps=new Map(), rows=[];for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++){const d=X[i]^X[j], m=(1<<i)^(1<<j);if(reps.has(d))rows.push(m^reps.get(d));else reps.set(d,m)}return X.length-rank(X.map(x=>(1<<n)|x))-rank(rows)}
  function freiman(Y){const d=new Map([[0,0]]);for(let i=0;i<Y.length;i++)for(let j=i+1;j<Y.length;j++){let a=Y[i][0]^Y[j][0], b=Y[i][1]^Y[j][1];if(d.has(a)&&d.get(a)!==b)return false;d.set(a,b)}return true}
  function hasShortOdd(Y,m){for(let s=1;s<1<<Y.length;s++){let x=0,h=0,k=0;for(let i=0;i<Y.length;i++)if(s>>i&1){x^=Y[i][0];h^=Y[i][1];k++}if(k%2===0&&k<m&&x===0&&h===1)return true}return false}
  const stats={exhaustive:0,sharpSets:0,nonrigidSets:0,extensions:0,affineTranslations:0,nonaffineTranslations:0,stabilityChecks:0};
  for(let n=1;n<=4;n++){const N=1<<n;for(let mask=1;mask<1<<N;mask++){const X=[];for(let x=0;x<N;x++)if(mask>>x&1)X.push(x);let g=relationGap(X,n);assert(g>=0,"negative gap");stats.exhaustive++;if(g){stats.nonrigidSets++;assert(8*X.length<=3*N,"density bound");if(8*X.length===3*N){stats.sharpSets++;assert(X.length===6&&rank(X.map(x=>(1<<n)|x))===5,"sharp circuit");const D=new Set();for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)D.add(X[i]^X[j]);assert(D.size===15,"sharp Sidon")}}}}
  for(const m of [6,8,10]){const n=m-2,N=1<<n,C=[[0,0],...Array.from({length:n},(_,i)=>[1<<i,0]),[N-1,1]];assert(freiman(C)&&!hasShortOdd(C,m),"base circuit");for(let x=0;x<N;x++)if(!C.some(c=>c[0]===x))for(let h=0;h<=1;h++){assert(hasShortOdd([...C,[x,h]],m),"extra point must shorten circuit");stats.extensions++}}
  let seed=0x1632026;function random(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n}
  const C=[[0,0],[1,0],[2,0],[4,0],[8,0],[15,1]];
  function make(T){return T.flatMap((t,q)=>C.map(([x,h])=>[(q<<4)|(x^(t&15)),h^(t>>4)]))}
  function affine(T){return T.every((v,q)=>T.every((w,r)=>(v^w)===(T[0]^T[q^r])))}
  for(let i=0;i<480;i++){const n=2+i%2,N=1<<n,c=random(32),a=Array.from({length:n},()=>random(32)),T=Array.from({length:N},(_,q)=>a.reduce((t,b,j)=>t^((q>>j&1)?b:0),c));if(i%2)T[1]^=1+random(31);assert(freiman(make(T))===affine(T),"translation classification");if(affine(T))stats.affineTranslations++;else stats.nonaffineTranslations++}
  for(let i=0;i<80;i++){const n=3,N=1<<n,c=random(32),a=Array.from({length:n},()=>random(32)),T=Array.from({length:N},(_,q)=>a.reduce((t,b,j)=>t^((q>>j&1)?b:0),c)),Y=make(T),full=new Map(Y.map(([x,h])=>[x,h]));let X=Y.slice();for(let j=0;j<3;j++)X.splice(random(X.length),1);assert(32*X.length>11*16*N&&freiman(X),"near sharp base");for(let j=0;j<24;j++){const x=random(16*N),h=random(2);if(X.some(y=>y[0]===x))continue;const valid=freiman([...X,[x,h]]);assert(valid===(full.get(x)===h),"stability extension");stats.stabilityChecks++}}
  return stats;
}
console.log(JSON.stringify(audit(),null,2));
