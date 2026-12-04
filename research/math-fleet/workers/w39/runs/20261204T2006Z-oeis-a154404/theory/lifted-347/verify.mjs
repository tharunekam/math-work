function verifyExtension(wheelText,treeText,cert){
 const need=(t,m)=>{if(!t)throw new Error(m)};
 const asBigRecord=t=>JSON.parse(t.replace(/:\s*(\d+)(?=\s*[,}])/g,':"$1"'));
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const powmod=(a,n,m)=>{let v=1n;while(n){if(n&1n)v=v*a%m;a=a*a%m;n>>=1n}return v};
 const fib=(n,p)=>{let a=0n,b=1n;for(let x of n.toString(2)){let c=a*((2n*b-a+p)%p)%p,d=(a*a+b*b)%p;[a,b]=x==="0"?[c,d]:[d,(c+d)%p]}return a};
 const old=asBigRecord(wheelText),records=asBigRecord(treeText),seen=new Set(["2"]);
 for(let key of Object.keys(records).sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)){let n=BigInt(key),o=records[key],g=BigInt(o.witness),f=1n;need(g>1n&&g<n&&powmod(g,n-1n,n)===1n,"order");for(let [q,e] of Object.entries(o.factors)){need(seen.has(q)&&BigInt(e)>0n,"factor");f*=BigInt(q)**BigInt(e);need(gcd(powmod(g,(n-1n)/BigInt(q),n)-1n,n)===1n,"Lucas")}need(f===n-1n,"product");seen.add(key)}
 const weight=p=>{let half=(p+1n)/2n,d=2000n,ref=p**d,step=half**d;let k=BigInt(Math.floor(2000*Math.log(2/(1+1/Number(p)))/Math.log(Number(p))));while(p**k*step>ref)k--;while(p**(k+1n)*step<=ref)k++;return Number(k)};
 const L=10080,weights=new Int32Array(L),hits=new Uint16Array(L),used=new Set(),inputs=[];
 for(let [ps,rs] of Object.entries(old)){need(seen.has(ps),"unknown base prime");let p=BigInt(ps),r=BigInt(rs),w=weight(p),a=0n,b=1n;need(r>=0&&r<p,"residue");for(let s=0;s<L;s++){if(a===r){weights[s]+=w;hits[s]++}[a,b]=[b,(a+b)%p]}need(!a&&b===1n,"base period");used.add(ps);inputs.push([p,r,w])}
 let total=Array.from({length:L/3},(_,i)=>weights[3*i]),mod=1n,minima=[];let baseMin=Math.min(...total);need(hits.every(x=>x>0),"base not full");for(let {lift_multiplier:k,assignments} of cert.groups){need(gcd(mod,BigInt(k))===1n,"coupled lifts");mod*=BigInt(k);let K=k*L,ws=new Uint16Array(K/3);for(let {p,residue:r,weight:w} of assignments){need(Number.isSafeInteger(p)&&p>=3&&p<=1000000&&Number.isInteger(r)&&r>=0&&r<p&&!used.has(String(p)),"fresh prime");for(let d=2;d*d<=p;d++)need(p%d!==0,"composite");need(weight(BigInt(p))===w,"exact weight");let a=0,b=1;for(let s=0;s<K;s++){if(s%3===0&&a===r)ws[s/3]+=w;[a,b]=[b,(a+b)%p]}need(a===0&&b===1,"lift period");used.add(String(p));inputs.push([BigInt(p),BigInt(r),w])}
 let arg=new Uint16Array(L/3);for(let i=0;i<L/3;i++){let m=ws[i];for(let h=1;h<k;h++){let val=ws[i+h*(L/3)];if(val<m){m=val;arg[i]=h}}total[i]+=m}minima.push([k,arg])}
 let m=Math.min(...total),idx=total.indexOf(m),b=3*idx,h=0n,P=1n;for(let [k,a] of minima){let u=BigInt(k);while(h%u!==BigInt(a[idx]))h+=P;P*=u}let s=BigInt(b)+BigInt(L)*h,worst=inputs.filter(([p,r])=>fib(s,p)===r);need(worst.reduce((z,v)=>z+v[2],0)===m,"CRT witness fast-doubling mismatch");need(m===cert.minimum_certified_integer_weight&&m>=1200,"failed lower bound");return {status:"PASS",scale:2000,old_prime_count:Object.keys(old).length,recursive_primality_tree_size:seen.size,new_primes_verified_by_trial_division:inputs.length-Object.keys(old).length,all_primes:inputs.length,base_even_minimum:baseMin,expanded_even_minimum:m,minimum_base_cells:total.map((v,i)=>v===m?3*i:-1).filter(q=>q>=0),combined_index_period:(BigInt(L)*mod).toString(),explicit_minimizing_index:s.toString(),witness_primes_at_index:worst.map(x=>x[0].toString()),base_cells_without_witness:hits.filter(x=>!x).length,formalized_in_Lean:false,root_proved:false}
}

const {readFileSync} = await import("node:fs");
const read = name => readFileSync(new URL(name,import.meta.url),"utf8");
console.log(JSON.stringify(verifyExtension(read("../weighted-joint-55.json"),read("../pratt-certificates.json"),JSON.parse(read("./certificate.json"))),null,2));
