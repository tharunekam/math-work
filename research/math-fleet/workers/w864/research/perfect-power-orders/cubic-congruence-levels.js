'use strict';
function valuation(n,p){let w=0;while(n%p===0n){n/=p;w++;}return w;}
function exactLevel(v,p,a,w){
 const M=4*a,m=M-3*w;if(w<1||m<1)return 'undecided';
 const L=p**BigInt(w),b=v**4n*p**BigInt(m);
 if(L>=(b+1n)**2n)return 'cube-boundary';
 if(w<=m+(p===2n?1:0)||w>2*m)return 'undecided';
 const c=b*b/L;
 return p**BigInt(m)>=16n*c*c?'cubic-congruence':'undecided';
}
function verify(){
 const records=[];for(const [v,p] of [[1n,2n],[2n,17n],[3n,65537n],[5n,1000000007n],[1n,101n]]){
  for(const a of [6,12,30,60,120,300]){
   let cube=0,cubic=0,remaining=[];
   for(let w=1;w<=Math.floor(4*a/3);w++){
    const reason=exactLevel(v,p,a,w);if(reason==='cube-boundary')cube++;else if(reason==='cubic-congruence')cubic++;else if(3*w!==4*a)remaining.push(w);
   }
   records.push({v:String(v),p:String(p),a,cube,cubic,maxRemainingBelowCube:Math.max(0,...remaining)});
  }
 }
 let audited=0,flagged=0;
 for(let k=2;k<=500;k++){
  const n=k**4+1;let t=n,ds=[1];
  function add(p,e){let a=1,old=ds.slice();for(let i=1;i<=e;i++){a*=p;for(let d of old)ds.push(d*a);}}
  for(let p=2;p*p<=t;p+=(p===2?1:2))if(t%p===0){let e=0;while(t%p===0){t/=p;e++;}add(p,e);}
  if(t>1)add(t,1);
  let v=k;
  for(let p=2;p<=v;p++)if(v%p===0){
   let a=0;while(v%p===0){a++;v/=p;}
   const base=BigInt(k/p**a),P=BigInt(p);
   for(let w=1;w<=a*4;w++)if(exactLevel(base,P,a,w)!=='undecided')flagged++;
   for(const d of ds)if(d!==1&&d!==n){const w=valuation(BigInt(d-1),P);audited++;
    if(exactLevel(base,P,a,w)!=='undecided')throw Error('actual divisor wrongly removed');}
  }
 }
 return {actualValuationsAudited:audited,excludedCandidateLevels:flagged,parameterPanels:records};
}
module.exports={verify,exactLevel};if(require.main===module)console.log(JSON.stringify(verify(),null,2));
