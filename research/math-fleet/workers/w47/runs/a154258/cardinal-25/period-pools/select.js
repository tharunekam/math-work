'use strict';
// This bounded prime pool is intended for finding covers. It need not contain
// every prime whose full Fibonacci pair period divides D.
const selectPeriods=(P,H)=>{
 const small=new Int32Array(2*P+3);
 for(let i=2;i<small.length;i++)if(small[i]===0){small[i]=i;if(i*i<small.length)for(let j=i*i;j<small.length;j+=i)if(small[j]===0)small[j]=i}
 function factors(n){const out=[];while(n>1){const q=small[n];let v=0;while(n%q===0){n/=q;v++}out.push([q,v])}return out}
 function reset(i,p){let a=0,b=1;for(const ch of i.toString(2)){const c=a*((2*b-a+p)%p)%p,d=(a*a+b*b)%p;if(ch==='0'){a=c;b=d}else{a=d;b=(c+d)%p}}return a===0&&b===1}
 const by=new Map;let all=0,short=0;for(let p=3;p<=P;p+=2)if(small[p]===p){all++;let T=p===5?20:p%5===1||p%5===4?p-1:2*(p+1);
 if(!reset(T,p))throw Error("bad initial period "+p);for(const[q] of factors(T))while(T%q===0&&reset(T/q,p))T/=q;
 if(T>H)continue;let g=by.get(T);if(!g)by.set(T,g=[]);g.push(p);short++}
 const options=[];
 for(let D=5040;D<=H;D+=6){const df=factors(D);if(df.some(([q])=>q>19))continue;
   let pool=[];for(let ti=1;ti*ti<=D;ti++)if(D%ti===0){for(const t of (ti*ti===D?[ti]:[ti,D/ti])){const ps=by.get(t);if(ps)for(const p of ps)pool.push([p,t]);}}
   const old=pool.length;let lifted=true;while(lifted){lifted=false;
    for(const [q,e] of df)if(q>=5)for(let j=e;j>=1;j--){
      const cutoff=q**j,den=q**e;let total=0;
      for(const [p,t] of pool)if(t%cutoff===0){let v=j,k=cutoff;while(t%(k*q)===0){v++;k*=q}total+=2*q**(e-(v-j+1))}
      if(total>0&&total<den){pool=pool.filter(([p,t])=>t%cutoff!==0);lifted=true}
    }}
   if(pool.length<27)continue;pool.sort((a,b)=>a[0]-b[0]);const q=pool.map(z=>z[0]);if(q.at(-1)<2309||q.at(-2)<503||q.at(-3)<157)continue;
   // Largest densities come from short periods, with short-period primes
   // potentially more influential than 1/p. This score just ranks trials.
   let score=0;for(const [p,t] of pool)score+=Math.max(1/p,1/t);
   options.push({D,original_size:old,size:pool.length,score,largest:q.at(-1),pool});
 }
 options.sort((a,b)=>b.score-a.score||b.size-a.size||a.D-b.D);
 return {P,H,tested_primes:all,period_at_most_H:short,options};
};
const sample=(pool,D,parity,n,seed)=>{
 if(!Number.isSafeInteger(D)||D%6||n<1||!Number.isSafeInteger(seed))throw Error("bad pool/sample");
 let x=seed>>>0;
 const next=()=>{x^=x<<13;x^=x>>>17;x^=x<<5;return x>>>0};
 const pairs=[],seen=new Set();
 while(pairs.length<n){const s=next()%D,t=next()%D,o=s%3!==0,u=t%3!==0;if((!o&&!u)||Number(o!==u)===parity)continue;const id=s*D+t;if(seen.has(id))continue;seen.add(id);pairs.push([s,t])}
 return {pairs};
};
const fit=(pool,D,data,restarts,seed)=>{
 let x=seed>>>0;const rand=()=>{x^=x<<13;x^=x>>>17;x^=x<<5;return x>>>0};
 const pairs=data.pairs,n=pairs.length;
 const rows=pool.map(([q,T])=>{const fib=new Uint32Array(T);let a=0,b=1;for(let j=0;j<T;j++){fib[j]=a;[a,b]=[b,(a+b)%q]}
 const indices=new Map,values=[];const col=new Uint32Array(n),head=new Int32Array(n).fill(-1),next=new Int32Array(n);for(let i=0;i<n;i++){const [s,t]=pairs[i],v=fib[t%T],r=(fib[s%T]+v*v)%q;let k=indices.get(r);if(k===undefined){k=values.length;indices.set(r,k);values.push(r)}next[i]=head[k];head[k]=i;col[i]=k}return{q,col,head,next,values};});
 const hist=new Uint16Array(n),order=rows.map((_,i)=>i),counts=new Uint16Array(n),selected=new Int32Array(rows.length);
 function remove(j){if(selected[j]<0)return;for(let i=rows[j].head[selected[j]];i>=0;i=rows[j].next[i])--counts[i];selected[j]=-1}
 function choose(j){const r=rows[j];remove(j);hist.fill(0,0,r.values.length);let h=0;for(let i=0;i<n;i++)if(!counts[i])h=Math.max(h,++hist[r.col[i]]);const u=rand()%r.values.length;let k=u;while(hist[k]!==h)k=(k+1)%r.values.length;selected[j]=k;for(let i=r.head[k];i>=0;i=r.next[i])++counts[i]}
 function shuffle(t){for(let i=t.length-1;i>0;i--){let k=rand()%(i+1);[t[i],t[k]]=[t[k],t[i]]}}
 let best=null;const traces=[];
 for(let run=0;run<restarts;run++){selected.fill(-1);counts.fill(0);let indices=order.slice();
 if(run%2)shuffle(indices);for(const j of indices)choose(j);
 for(let cycle=0;cycle<15;cycle++){shuffle(indices);if(cycle&&cycle%5===0)for(let z=0;z<Math.ceil(rows.length/7);z++)remove(indices[z]);for(const j of indices)choose(j);
 let holes=0;for(const c of counts)if(!c)holes++;if(!best||holes<best.holes){best={holes,residues:rows.map((r,j)=>[r.q,r.values[selected[j]]])};traces.push({run,cycle,holes})}}}
 return {D,primes:rows.length,training:n,restarts,seed,holes:best.holes,residues:best.residues,traces};
};
function extended(a,b){if(!b)return [1n,0n];const [u,v]=extended(b,a%b);return [v,u-(a/b)*v];}
function classes(){
    const options=selectPeriods(1000000,100800).options, out=[];
    const lower=10000000000000001n, upper=9000000000000000000n;
    for (const D of [55440,100800]) for (const parity of [0,1]) {
        const pool=options.find(v=>v.D===D).pool;
        const data=sample(pool,D,parity,4096,4705);
        const candidate=fit(pool,D,data,16,4709+parity);
        const small=candidate.residues.slice(0,12);
        let m=2n,r=BigInt(parity);
        for(const [q,v] of small){const p=BigInt(q),t=(((BigInt(v)-r)*extended(m,p)[0])%p+p)%p;r+=m*t;m*=p;}
        const first=r+(lower>r?(lower-r+m-1n)/m:0n)*m, count=(upper-first)/m+1n;
        out.push({D,parity,residue:String(r),modulus:String(m),first:String(first),count:String(count),training_points:candidate.training,train_holes:candidate.holes,wheel:small,full_pool_residues:candidate.residues});
    }
    return out;
}
module.exports={selectPeriods,sample,fit,classes};
if(require.main===module) console.log(JSON.stringify(classes(),null,2));
