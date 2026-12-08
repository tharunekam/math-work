function verifyNewPrefix(low,high,step=1000000,cap=1300000){
 const root=Math.floor(Math.sqrt(high))+1,small=new Uint8Array(root+1);small.fill(1,2);for(let p=2;p*p<=root;p++)if(small[p])for(let x=p*p;x<=root;x+=p)small[x]=0;
 const primes=[];for(let p=3;p<=root;p+=2)if(small[p])primes.push(p);
 const fib=[0,1];while(fib.at(-1)<=high)fib.push(fib.at(-1)+fib.at(-2));const maps=[new Map,new Map];
 for(let t=2;fib[t]**2<=high-4;t++)for(let s=2;fib[s]+fib[t]**2<=high-3;s++){let u=fib[s]+fib[t]**2;if((fib[s]%2||fib[t]%2)&&!maps[1-u%2].has(u))maps[1-u%2].set(u,[s,t])}
 const offsets=maps.map(m=>[...m.keys()].sort((a,b)=>a-b)),pairs=offsets.map(a=>a.filter(u=>u<=cap)),fallback=offsets.map(a=>a.filter(u=>u>cap));
 function divisor(n){if(n%2===0)return 2;for(const p of primes){if(p*p>n)break;if(n%p===0)return p}return 0}
 const records=[];for(let lo=low;lo<=high;lo+=step){let hi=Math.min(high,lo+step-1),left=lo-cap;if(left%2===0)left--;const count=Math.floor((hi-left)/2)+1,bits=new Uint8Array(count);bits.fill(1);
 for(const p of primes){if(p*p>hi)break;let x=Math.max(p*p,Math.ceil(left/p)*p);if(x%2===0)x+=p;
 for(let j=(x-left)/2;j<count;j+=p)bits[j]=0}
 let info=[0,1].map(parity=>({parity,count:0,small:0,large:0,largest_minimum:0,attaining:0}));for(let n=lo;n<=hi;n++){let k=n%2,w=0,arr=pairs[k];for(let j=0;j<arr.length;j++){const u=arr[j];if(bits[(n-u-left)/2]){w=u;break}}if(w){info[k].small++}else{for(const u of fallback[k]){if(u+3>n)break;if(!divisor(n-u)){w=u;break}}if(!w)throw Error("uncovered input "+n);info[k].large++}info[k].count++;if(w>info[k].largest_minimum){info[k].largest_minimum=w;info[k].attaining=n}}
 for(const q of info){const n=q.attaining,u=q.largest_minimum,p=n-u;const [s,t]=maps[q.parity].get(u);if(divisor(p)||fib[s]+fib[t]**2!==u||n!==p+u)throw Error("unproved max");let factors=[];for(const v of offsets[q.parity]){if(v>=u)break;const d=divisor(n-v);if(d<=1||d>=n-v||(n-v)%d)throw Error("max below");factors.push([v,d])}q.extremal={p,s,t,smaller_displacements_and_divisors:factors}}
 if(info[0].count+info[1].count!==hi-lo+1)throw Error("cardinality");records.push({lo,hi,parities:info})}
 return{low,high,count:high-low+1,uncovered:0,prime_table_limit:root,segment_step:step,small_shift_cap:cap,records}
}
module.exports={verifyNewPrefix};
if(require.main===module){const [lo,hi,step,cap]=process.argv.slice(2).map(Number);if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<3000000000001||hi<lo||hi>4000000000000)throw Error('expected fourth-trillion bounds');console.log(JSON.stringify(verifyNewPrefix(lo,hi,step,cap)));}
