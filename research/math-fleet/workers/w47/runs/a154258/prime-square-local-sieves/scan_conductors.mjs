const evaluate=(ps,B,K)=>{
const M=ps.reduce((a,b)=>a*b,1),f=[0,1];while(f.at(-1)<=B)f.push(f.at(-2)+f.at(-1));const reps=new Map();
for(let s=2;s<f.length;s++)for(let t=2;t<f.length;t++){let h=f[s]+f[t]**2;if(h<=B&&(s%3||t%3))reps.set(h,[s,t])}
const shifts=[...reps.keys()].sort((a,b)=>a-b),ok=new Uint8Array(M);ok.fill(1);for(let q of ps)for(let n=0;n<M;n+=q)ok[n]=0;
const active=Int32Array.from({length:M},(_,i)=>i), hit=new Uint8Array(M),left=Array(K+1).fill(M),rows=[];
let used=M;for(const h of shifts){
 let out=0;const delta=Array(K+1).fill(0),ex=Array.from({length:K+1},()=>[]);
 for(let j=0;j<used;j++){let a=active[j],r=a-h;if(r<0)r+=M;if(ok[r]){let k=++hit[a];delta[k]++;if(ex[k].length<10)ex[k].push(a)}if(hit[a]<K)active[out++]=a}
 used=out;for(let k=1;k<=K;k++){left[k]-=delta[k];if(!left[k]&&delta[k])rows.push({k,T:h,pair:reps.get(h),extremal_count:delta[k],extremal_examples:ex[k]})}if(!used)break
}
for(const row of rows){let last=4,witness=[];for(let n=5;n<row.T+3;n++){let hits=shifts.filter(h=>h+3<=n&&ok[(n-h)%M]);if(hits.length<row.k){last=n;witness=hits}}row.conductor=last+1;row.last_bad_shifts=witness}
return {primes:ps,M,B,K,rows,unresolved:left.slice(1)};
};
process.stdout.write(JSON.stringify(evaluate([2,3,5,7,11,13,17,19],20000,10),null,2)+"\n");
