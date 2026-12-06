"use strict";
const certificate={"tree":[[[6,7],[4,8]],[[[1,2],3],[5,9]]],"blocks":[{"weight":1,"length":2,"ratio":-1},{"weight":3,"length":4,"ratio":1},{"weight":4,"length":2,"ratio":1},{"weight":4,"length":3,"ratio":-1},{"weight":5,"length":9,"ratio":-1},{"weight":6,"length":7,"ratio":-1},{"weight":7,"length":6,"ratio":1},{"weight":9,"length":5,"ratio":1},{"weight":16,"length":21,"ratio":-1},{"weight":24,"length":15,"ratio":-1},{"weight":84,"length":4,"ratio":1},{"weight":90,"length":4,"ratio":1},{"weight":672,"length":15,"ratio":1},{"weight":720,"length":14,"ratio":1}],"period":20160,"bound":4};
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function kernel(tree,gen,rows,profile){
  function weight(t){if(typeof t==="number")return t;const a=weight(t[0]),b=weight(t[1]);return 2*a/gcd(a,b)*b;}
  if(typeof tree==="number"){rows[tree-1]=gen;return;}
  const [u,v]=tree,a=weight(u),b=weight(v),L=a/gcd(a,b)*b,ma=L/a,mb=L/b;
  function ratio(w,m){if(m===1)return 1;const key=w+","+m,x=profile.get(key);if(!x||!x.length)throw Error("block mismatch");return x.pop();}
  const x=ratio(a,ma),y=ratio(b,mb);
  kernel(u,n=>x**(n%ma),rows,profile);
  kernel(v,n=>y**(n%mb)*(Math.floor(n/mb)%2?-1:1)*gen(Math.floor(n/(2*mb))),rows,profile);
}
function convolveSparse(prev, pairs){
  const top=pairs[pairs.length-1][0],next=Array(prev.length+top).fill(0n);
  for(const [d,z] of pairs)for(let i=0;i<prev.length;i++)next[i+d]+=z*prev[i];
  return next;
}
function verify(){
  const {blocks,tree,period}=certificate,profile=new Map(),rows=[];
  let Q=[1n],den=[1n],num=[1n];
  for(const {weight:w,length:b,ratio:r} of blocks){
    const key=w+","+b;if(!profile.has(key))profile.set(key,[]);profile.get(key).push(r);
    Q=convolveSparse(Q,Array.from({length:b},(_,j)=>[j*w,BigInt(r**j)]));
    den=convolveSparse(den,[[0,1n],[w,BigInt(-r)]]);
    num=convolveSparse(num,[[0,1n],[b*w,BigInt(-(r**b))]]);
  }
  const X=convolveSparse(Q,den.map((z,i)=>[i,z]).filter(([,z])=>z!==0n));if(X.length!==num.length||X.some((v,i)=>v!==num[i]))throw Error("geometric identity failed");
  kernel(tree,()=>1,rows,profile);if([...profile.values()].some(x=>x.length)||rows.length!==9)throw Error("unused block");
  if(Q.length!==period-44)throw Error("unexpected numerator degree");
  const counts=Array(5).fill(0);
  for(let n=0;n<period;n++){const z=Q[n]||0n,i=Number(z<0n?-z:z);if(i>4)throw Error("bound failed");counts[i]++;}
  if(!counts[4])throw Error("missing extremal coefficient");
  const cap=384;let prod=Array(cap+1).fill(0n);prod[0]=1n;
  for(let w=1;w<=9;w++){let nxt=prod.slice();for(let j=1;j*w<=cap;j++){let s=rows[w-1](j);if(Math.abs(s)!==1)throw Error("invalid row");for(let d=j*w;d<=cap;d++)nxt[d]+=BigInt(s)*prod[d-j*w];}prod=nxt;}
  if(prod.some((v,n)=>v!==Q[n]))throw Error("raw series mismatch");
  return{period,numerator_degree:Q.length-1,absolute_value_counts:counts,first_extremum:Q.findIndex(z=>z===4n||z===-4n),raw_checked_through:cap};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={certificate,verify};