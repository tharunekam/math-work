// Exact signed cancellations for full time periods, plus a separate deterministic
// test on general right-bounded initial rows chosen to realize a white ray.
import assert from 'node:assert/strict';
function signedStage(K,e){const P=2**e,Q=2*P,n=BigInt(Q),mask=(1n<<n)-1n,wide=(1n<<(n+1n))-1n,half=(1n<<BigInt(P))-1n;let a=0n,b=mask,gate=mask,minus=0n;
 const rotate=(x,i)=>i===0?x:((x>>BigInt(i))|(x<<(n-BigInt(i))))&mask;
 for(let j=1;j<=2*K;j++){let c=((a|b)<<1n)&wide;for(let k=1;k<Q;k*=2)c^=(c<<BigInt(k))&wide;
   if((c>>n)!==0n)throw Error('reported period is not closed');c&=mask;
   if(j%2){const i=(j-1)/2;gate&=mask^rotate(c,i);}else{const i=j/2;minus^=rotate(c,i-1);}
   a=b;b=c;
 }
 const plus=gate&(mask^minus),negative=gate&minus,ph=plus&half,nh=negative&half;
 if(ph!==(negative>>BigInt(P))||nh!==(plus>>BigInt(P)))throw Error('failed pointwise paired cancellation');
 const pop=x=>{let t=0;for(const c of x.toString(16))t+=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4][parseInt(c,16)];return t};
 return {K,oldPeriod:P,sum:0,positive:pop(plus),negative:pop(negative),zero:Q-pop(gate)};
}
function arbitraryTrials(limit=32){let random=123456789,positive=0,negative=0,mismatches=0;
 function bit(){random^=random<<13;random^=random>>>17;random^=random<<5;return random&1}
 const tick=r=>r^((r<<1n)|(r<<2n));
 for(let m=1;m<=limit;m++)for(let trial=0;trial<40;trial++){
   let seed=1n;for(let j=2;j<=2*m;j+=2)if(bit())seed|=1n<<BigInt(j);
   for(let i=0;i<m;i++){let r=seed;for(let t=0;t<i;t++)r=tick(r);if((r>>BigInt(2*i+1))&1n)seed^=1n<<BigInt(2*i+1)}
   let r=seed,parity=0;for(let i=0;i<m;i++){if((r>>BigInt(2*i+1))&1n)mismatches++;parity^=Number((r>>BigInt(2*(i+1)))&1n);r=tick(r)}
   const terminal=Number((r>>BigInt(2*m))&1n);if(terminal!==(1^parity))mismatches++;if(terminal)positive++;else negative++;
 }return {maximumDepth:limit,samples:limit*40,positive,negative,mismatches}
}
const stages=[[2,2],[3,3],[8,7],[12,8],[17,12],[18,13],[24,18],[27,21]].map(([K,e])=>signedStage(K,e));
const trials=arbitraryTrials();
assert.equal(trials.mismatches,0);
console.log(JSON.stringify({stages,trials},null,2));
