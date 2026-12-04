function auditSeed(wheel,cert,cell,seed){
 const asBig=t=>BigInt(t),n=BigInt("0x"+seed.seed_hex),mods=[...Object.entries(wheel).map(([p,r])=>[BigInt(p),BigInt(r)]),...cert.groups.flatMap(g=>g.assignments.map(x=>[BigInt(x.p),BigInt(x.residue)]))];
 const fib=(i,p)=>{let M=[1n,1n,1n,0n],R=[1n,0n,0n,1n];const mul=(A,B)=>[(A[0]*B[0]+A[1]*B[2])%p,(A[0]*B[1]+A[1]*B[3])%p,(A[2]*B[0]+A[3]*B[2])%p,(A[2]*B[1]+A[3]*B[3])%p];while(i){if(i&1n)R=mul(R,M);M=mul(M,M);i>>=1n}return R[1]};
 const val=(n,p)=>{let v=0n;for(let j=p;j<=2n*n;j*=p)v+=2n*n/j-2n*(n/j);return v};
 if(BigInt(cell.index)%3n!==0n||mods.length!==347||n<3n)throw Error("domain");
 let wz=[],other=0,min=1e6;for(let [p,r] of mods){let w=fib(BigInt(cell.index),p)===r;if(w){wz.push(String(p));if(val(n,p)!==0n)throw Error("witness carry")}else{other++;for(let d of [-1n,0n,1n]){let v=val(n+d,p);if(v<=0n)throw Error("missing outside carry");min=Math.min(min,Number(v))}}}if(wz.join()!=="3,11"||other!==345)throw Error("bad witnesses");return {status:"PASS",Fibonacci_index:cell.index,seed_bits:n.toString(2).length,witness_primes:wz,other_primes:other,other_central_binomial_valuations_checked:other*3,minimum_other_valuation:min}
}

const {readFileSync} = await import("node:fs");
const read=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const wheel=Object.fromEntries([...read("../weighted-joint-55.json").matchAll(/"(\d+)":\s*(\d+)/g)].map(m=>[m[1],m[2]]));
const seed=JSON.parse(read("./two-witness-seed.json"));
console.log(JSON.stringify(auditSeed(wheel,JSON.parse(read("./certificate.json")),seed,seed),null,2));
