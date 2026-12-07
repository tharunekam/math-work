// Direct finite-ring versus infinite-singleton check and two differently oriented
// exact periodic-front computations. Run: node check-wrap.mjs
import assert from 'node:assert/strict';
function census(K,max){const bits=2*K+2,N=(1n<<BigInt(bits))-1n;let q=1n,period=0,live=[],passed=[],pre=[];for(let t=0;t<=max+K;t++){if(t>0&&q===1n&&!period)period=t;if(period&&t>=period+K)break;if(!period||t<period)live.push(t);let after=[];for(const m of live){let i=t-m;if((q>>BigInt(2*i+1)&1n)===0n){if(i===K)passed.push(m);else after.push(m)}}live=after;q=(q^((q<<1n)|(q<<2n)))&N}if(!period)throw Error('period exceeds '+max);return {K,front_width:bits,period,exceptional_residues:passed};}
function packed(K,logP){const P=2**logP,p=BigInt(P),mask=(1n<<p)-1n,ext=(1n<<(p+1n))-1n;let a=0n,b=mask,winners=mask;let columns=1;for(let j=1;j<=2*K+1;j++){let t=((a|b)<<1n)&ext;for(let l=0;l<logP;l++)t^=(t<<BigInt(2**l))&ext;if(((t>>p)&1n)!==0n)throw Error('not a period at '+j);const c=t&mask;if(j%2===1){let u=BigInt((j-1)/2);const lifted=((c>>u)|(c<<(p-u)))&mask;winners&=mask^lifted}a=b;b=c;columns++}let ans=[];while(winners){let bit=winners&-winners;ans.push(bit.toString(2).length-1);winners^=bit}return {K,front_width:columns,period:P,exceptional_residues:ans}}
function direct(N) {
  let row=1n;
  const center=[], first=Array(N).fill(-1);
  for(let t=0;t<=N;t++){
    center.push(Number((row>>BigInt(t))&1n));
    for(let j=t;j<N && j<=2*t;j++)
      if(first[j]<0 && ((row>>BigInt(j))&1n)) first[j]=t;
    row=(row<<2n)^((row<<1n)|row);
  }
  const equal=[];
  for(let n=1;n<=N;n++){
    let u=1n;
    const top=BigInt(n-1),mask=(1n<<BigInt(n))-1n;
    for(let t=0;t<n;t++){
      assert.equal(Number(u&1n),center[t]);
      const west=((u<<1n)|(u>>top))&mask;
      const east=(u>>1n)|((u&1n)<<top);
      u=west^(u|east);
    }
    const ring=Number(u&1n);
    if(ring===center[n]) equal.push(n);
    assert.equal(ring^center[n],Number(first[n-1]!==-1));
  }
  return {n_max:N,all_first_wrap_equalities:equal,
    earlier_prefix_comparisons:N*(N+1)/2,first_boundary_comparisons:N};
}
const result={direct:direct(1500),screens:[]};
for(const [K,logP] of [[23,18],[26,21],[27,23],[30,25]]){
  const a=census(K,2**logP),b=packed(K,logP);
  assert.deepEqual(a,b);
  result.screens.push(a);
}
console.log(JSON.stringify(result,null,2));
