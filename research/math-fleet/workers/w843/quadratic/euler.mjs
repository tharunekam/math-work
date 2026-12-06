function checkCutoff(x){
 const ps=[];for(let n=2;n<=x;n++)if(ps.every(p=>n%p))ps.push(n);
 let D=1n,phi=1n,inflated=1n,weights=[1n];
 for(const q of ps){const p=BigInt(q);D*=p;phi*=p-1n;inflated*=p+2n;const next=Array(weights.length+1).fill(0n);for(let j=0;j<weights.length;j++){next[j]+=p*weights[j];next[j+1]+=weights[j]}weights=next}
 const X=BigInt(x);if(phi*X<D||inflated>D*X*X)throw Error("Euler envelope failed");
 if(weights.reduce((s,w,j)=>s+(j%2?-w:w),0n)!==phi||weights.reduce((s,w,j)=>s+(2n**BigInt(j))*w,0n)!==inflated)throw Error("Euler polynomial mismatch");
 let checks=0,tail=0n;for(let d=weights.length-1;d>=0;d--){if((2n**BigInt(d+1))*tail>X*X*D)throw Error("tail bound failed");checks++;tail+=weights[d]}
 const ell=X.toString(2).length-1,d=4*(ell+1)+1;let total=0n,sign=0n,choose=1n;
 for(let j=0;j<=d&&j<weights.length;j++){if(j)choose=choose*BigInt(ps.length-j+1)/BigInt(j);total+=choose;sign+=j%2?-weights[j]:weights[j]}
 if(2n*X*sign<D)throw Error("truncation below target density");
 const H=2n*X*total+1n;if(H*sign<=total*D)throw Error("rounded sieve certificate not positive");
 return {cutoff:x,primes:ps.length,checked_truncation_orders:checks,chosen_odd_order:d,subset_count:total.toString(),uniform_length:H.toString(),verified_rounding_budget:true};
}
function run(){
 const examples=[1,2,3,5,11,31,61,97,137,251,541,997,2003,5003];
 const rows=examples.map(checkCutoff);
 return {integer_checks:"exact natural numerators over the primorial denominator",checked_orders:rows.reduce((s,r)=>s+r.checked_truncation_orders,0),rows};
}

console.log(JSON.stringify(run(),null,2));
