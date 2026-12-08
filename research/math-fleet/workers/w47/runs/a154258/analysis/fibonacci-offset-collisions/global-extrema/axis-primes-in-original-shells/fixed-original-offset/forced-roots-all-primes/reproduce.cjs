function unrestrictedCensus(roots){
 const f=[0,1],N=1000000,cut=N*N+8,dict=new Map;while(f.at(-1)<=cut)f.push(f.at(-1)+f.at(-2));for(let s=2;f[s]<=cut;s++)for(let t=2;f[s]+f[t]**2<=cut;t++){const v=f[s]+f[t]**2;if(v%2!==1||v===11)continue;if(!dict.has(v))dict.set(v,[]);dict.get(v).push([s,t])}
 const shifts=[...dict.keys()].sort((a,b)=>a-b),ps=[],mark=new Uint8Array(2001);for(let q=2;q<mark.length;q++)if(!mark[q]){ps.push(q);if(q*q<mark.length)for(let j=q*q;j<mark.length;j+=q)mark[j]=1}
 function pow(a,e,n){let acc=1n;while(e){if(e&1n)acc=acc*a%n;a=a*a%n;e>>=1n}return acc}
 let small=0,mr=0,total=0,hits=0,labels=0;function check(p){for(const q of ps){if(q*q>p)return true;if(!(p%q)){small++;return false}}const n=BigInt(p);let e=n-1n,s=0;while(!(e%2n)){e/=2n;s++}
 for(const a of [2n,3n,5n,7n]){let x=pow(a,e,n);if(x===1n||x===n-1n)continue;for(let j=1;j<s&&x!==n-1n;j++)x=x*x%n;if(x!==n-1n){mr++;return false}}return true}
 function match(pairs,k){const usedS=new Set,usedT=new Set,usedP=new Set,chosen=[];
 function place(start){if(chosen.length===k)return true;for(let j=start;j<=pairs.length-(k-chosen.length);j++){const [vi,s,t]=pairs[j];if(usedS.has(s)||usedT.has(t)||usedP.has(vi))continue;
 usedS.add(s);usedT.add(t);usedP.add(vi);chosen.push(pairs[j]);if(place(j+1))return true;chosen.pop();usedS.delete(s);usedT.delete(t);usedP.delete(vi)}return false}return place(0)?chosen:null}
 const hist={},out=[],wanted=new Set,rank={},failed=[];for(const m of roots){let vals=[],pairs=[];for(let vi=0;vi<shifts.length;vi++){const v=shifts[vi],p=m*m+11-v;if(p<3)break;total++;if(!check(p))continue;vals.push(vi);wanted.add(p);hits++;for(const [s,t]of dict.get(v))pairs.push([vi,s,t])}
 let matching=null;for(let k=6;k>=1&&!matching;k--)matching=match(pairs,k);rank[matching?.length||0]=(rank[matching?.length||0]||0)+1;if(!matching||matching.length<6)failed.push([m,matching?.length||0]);labels+=pairs.length;hist[vals.length]=(hist[vals.length]||0)+1;out.push([m,vals,matching||[]])}
 return {roots:roots.length,shifts,all_labels:shifts.map(v=>dict.get(v)),inputs_tested:total,proper_small_divisors:small,strong_composite_witnesses:mr,prime_positive_candidates:hits,distinct_prime_candidates:wanted.size,prime_label_equations:labels,distinct_count_histogram:hist,matching_six_histogram:rank,smaller_matchings:failed,root_records:out,wanted:[...wanted].sort((a,b)=>a-b)}
}
module.exports={unrestrictedCensus};
