function rowMass(core,mid,extra,large,nrows=128){
 const L=10080,groups=[{k:1,mods:[[2n,1n],...Object.entries(core).map(([q,r])=>[BigInt(q),BigInt(r)]),...extra.additions.map(z=>[BigInt(z.p),BigInt(z.r)])]},...mid.groups.map(g=>({k:g.lift_multiplier,mods:g.assignments.map(z=>[BigInt(z.p),BigInt(z.residue)])}))];
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}const ids=[...Array.from({length:nrows},(_,i)=>i+1),large.t],C=[1n];for(let t=0;t<nrows;t++)C.push(C[t]*BigInt(4*t+2)/BigInt(t+2));const lc=Object.fromEntries(large.allPrimeRows.map(x=>[x.p,BigInt(x.catalan)]));lc["2"]=0n;
 const ph=[], ns=ids.length, alive=new Float64Array(ns*L);alive.fill(1); let P=L,M=1n,phi=1n;
 function pop(v){v-=((v>>>1)&0x55555555);v=(v&0x33333333)+((v>>>2)&0x33333333);return (((v+(v>>>4))&0x0f0f0f0f)*0x01010101)>>>24}
 for(const {k,mods} of groups){if(!Number.isInteger(k)||k<1||k>30||ph.some(x=>gcd(x,k)!==1))throw Error("lift groups");ph.push(k);P*=k;let masks=new Uint32Array(ns*L);masks.fill(2**k-1);
 for(const [p,r] of mods){M*=p;phi*=p-1n;let targets=new Map();let small=p<2000000000n;for(let i=0;i<ns;i++){let c=i===ns-1?lc[String(p)]:C[ids[i]]%p;if(c==null)throw Error("missing residue");let d=(r-c+p)%p;if(small)d=Number(d);if(!targets.has(d))targets.set(d,[]);targets.get(d).push(i*L)}
 let a=small?0:0n,b=small?1:1n,q=small?Number(p):p;
 for(let h=0;h<k;h++){let mask=~(1<<h);for(let j=0;j<L;j++){let rows=targets.get(a);if(rows)for(let off of rows)masks[off+j]&=mask;let c=a+b;if(c>=q)c-=q;a=b;b=c}}
 if(a!==(small?0:0n)||b!==(small?1:1n))throw Error("not a period");}
 for(let u=0;u<alive.length;u++)alive[u]*=pop(masks[u]);
 }if(P!==2248776129600||groups.flatMap(g=>g.mods).length!==356||new Set(groups.flatMap(g=>g.mods.map(z=>String(z[0])))).size!==356)throw Error("wheel mismatch");
 let rows=ids.map((id,i)=>{let count=0;for(let j=0;j<L;j++)count+=alive[i*L+j];if(!Number.isSafeInteger(count)||count>P)throw Error("inexact count");return {t:id,classes:count}});
 function low(sum){return String(BigInt(sum)*M*1000000n/(phi*BigInt(P)))};let cumulative=0,first=null;for(let row of rows.slice(0,-1)){cumulative+=row.classes;if(!Number.isSafeInteger(cumulative))throw Error("sum not exact");if(first==null&&2n*BigInt(cumulative)*M>phi*BigInt(P))first=row.t}
 const m1=BigInt(rows[0].classes)*M,mn=BigInt(cumulative)*M,den=phi*BigInt(P);if(nrows===128 && !(10n*m1>7n*den && 60n*mn>54n*29n*den))throw Error("mean thresholds");const all=groups.flatMap(g=>g.mods);if(!all.every(([p,r])=>(r-4n)%p!==0n))throw Error("seed r−F4−C1");return {seed_t1_s:4,seed_t1_shift:4,row_one_M_over_totient_times_delta_gt_7_over_10:10n*m1>7n*den,prefix_mean_gt_54_using_log_phi_lt_29_over_60:60n*mn>54n*29n*den,modular_period:P,total_moduli:356,small_rows:nrows,rows,total_regular_classes:cumulative,M_decimal:String(M),totient_decimal:String(phi),fixed_row_lower_multiplier_millionths:low(cumulative),least_prefix_above_one_via_log_phi_lt_half:first,large_row:rows.at(-1),semantics:"Each row counts exactly the Fibonacci indices modulo the displayed period for which the residual class is a unit; parity and all 355 primes included. Largest t is separate from the finite prefix."};
}
import {readFileSync} from "node:fs";
const read=path=>readFileSync(new URL(path,import.meta.url),"utf8");
const core=Object.fromEntries([...read("../weighted-joint-55.json").matchAll(/"(\d+)":\s*(\d+)/g)].map(m=>[m[1],m[2]]));
const out=rowMass(core,JSON.parse(read("../lifted-347/certificate.json")),JSON.parse(read("certificate.json")),JSON.parse(read("large-row.json")),128);
console.log(JSON.stringify(out,null,2));
