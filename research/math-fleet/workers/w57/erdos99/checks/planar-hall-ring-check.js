function main(){
 const L=10729000n,L2=L*L,R=197n*L/100n,x=R*9271n/10729n,y=R*5400n/10729n;
 const A=[];for(const [a,b] of [[R,0n],[x,y],[y,x],[0n,R]])for(const i of [-1n,1n])for(const j of [-1n,1n]){let p=[i*a,j*b];if(!A.some(q=>p[0]===q[0]&&p[1]===q[1]))A.push(p)}
 const Q=[[1750,0],[1416,1029],[541,1664],[-541,1664],[-1416,1029],[-1750,0],[-1416,-1029],[-541,-1664],[541,-1664],[1416,-1029],[0,0]].map(p=>p.map(a=>BigInt(a)*L/1000n));
 const d2=(a,b)=>(a[0]-b[0])**2n+(a[1]-b[1])**2n, cross=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
 function assert(v,m){if(!v)throw Error(m)}
 function hull(A){const a=A.slice().sort((p,q)=>p[0]<q[0]?-1:p[0]>q[0]?1:p[1]<q[1]?-1:p[1]>q[1]?1:0);const half=a=>{let h=[];for(let p of a){while(h.length>1&&cross(h.at(-2),h.at(-1),p)<=0n)h.pop();h.push(p)}return h.slice(0,-1)};return half(a).concat(half(a.slice().reverse()))}
 const H=hull(A);assert(Q.every(p=>H.every((v,i)=>cross(v,H[(i+1)%H.length],p)>0n)),"interior");
 for(const S of [A,Q])for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)assert(d2(S[i],S[j])>=L2,"separation");
 const n=A.length,q=Q.length,s=n-q,D2=4n*R*R,G=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){assert(d2(A[i],A[j])<=D2,"diameter");if(d2(A[i],A[j])===D2)G.push([i,j])}
 const B=A.map(a=>Q.map((b,i)=>d2(a,b)<L2?i:-1).filter(i=>i>=0));
 assert(B.every(bs=>!bs.includes(q-1)),"isolated central insertion");
 let maximum=0,covers=0;
 for(let mask=0;mask<1<<n;mask++){if(!G.every(([a,b])=>!(mask>>a&1)||!(mask>>b&1)))continue;covers++;let count=0,free=Array(q).fill(true);for(let a=0;a<n;a++)if(mask>>a&1){count++;for(let b of B[a])free[b]=false}maximum=Math.max(maximum,count+free.filter(Boolean).length)}
 assert(maximum===11,"strict mixed optimum");
 let matchings=0,sourceReachTests=0,sourcePairTests=0,intersectionMin=n,largestReach=0;
 function enumerate(k,m,used){if(k===q-1){matchings++;let U=A.map((_,i)=>i).filter(i=>!used.has(i)),P=B.map((bs,a)=>bs.map(j=>m[j]).filter(b=>b!==undefined&&b!==a));assert(U.length===2,"two sources");let reaches=U.map(u=>{let v=new Set([u]),stack=[u];while(stack.length){let a=stack.pop();for(let b of P[a])if(!v.has(b)){v.add(b);stack.push(b)}}return v});for(let v of reaches){sourceReachTests++;assert(G.some(([a,b])=>v.has(a)&&v.has(b)),"source no diameter");largestReach=Math.max(largestReach,v.size)}let inter=[...reaches[0]].filter(v=>reaches[1].has(v)).length;sourcePairTests++;assert(inter>0,"disjoint reaches");intersectionMin=Math.min(intersectionMin,inter);return}for(let a=0;a<n;a++)if(!used.has(a)&&B[a].includes(k)){used.add(a);m[k]=a;enumerate(k+1,m,used);used.delete(a);delete m[k]}}
 enumerate(0,[],new Set());assert(matchings>0,"no max match");
 return {scale:L.toString(),originals:n,candidates:q,diameter_pairs:G.length,source_deficiency:s,matching_number:q-1,delta:1,lambda:n+1-maximum,max_strict_mixed_count:maximum,retained_original_subsets:covers,all_maximum_matchings:matchings,source_reach_tests:sourceReachTests,source_pair_tests:sourcePairTests,min_shared_originals:intersectionMin,max_reach_size:largestReach,scope:"Actual rational one-separated geometry; no claim A globally optimal",exit_code:0}
}
console.log(JSON.stringify(main(),null,2));
