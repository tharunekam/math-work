function audit(){
 const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
 const bits=(m,n)=>Array.from({length:n},(_,i)=>i).filter(i=>(m>>i)&1);
 const add=(g,u,v)=>{g[u]|=1<<v;g[v]|=1<<u};
 function explicitRank(g,mask=(1<<g.length)-1){let best=0;for(let s=mask;;s=(s-1)&mask){if(pop(s)>best&&bits(s,g.length).every(i=>!(g[i]&s)))best=pop(s);if(!s)break}return best}
 function dpRank(g){const memo=new Int8Array(1<<g.length);memo.fill(-1);memo[0]=0;function f(s){if(memo[s]>=0)return memo[s];let i=31-Math.clz32(s&-s),t=s&~(1<<i);return memo[s]=Math.max(f(t),1+f(t&~g[i]))}return f((1<<g.length)-1)}
 function augmented(g,X,c){const n=g.length,xs=bits(X,n),z=new Array(n+xs.length).fill(0),i1=new Map(xs.map((x,i)=>[x,n+i]));const copy=(x,b)=>b?i1.get(x):x;const out=bits(((1<<n)-1)^X,n);
 for(const u of out)for(const v of out)if(u<v&&(g[u]>>v&1))add(z,u,v);
 for(const x of xs)for(const u of out)if(g[x]>>u&1)add(z,copy(x,c(x,u)),u);
 for(const x of xs)for(const y of xs)if(!out.some(u=>(g[x]>>u&1)&&(g[y]>>u&1)&&!c(x,u)&&c(y,u)))add(z,x,copy(y,1));
 return z}
 function formula(A,p){let best=p;for(let U=1;U<1<<p;U++){const L=A.map((a,i)=>i).filter(i=>!(A[i]&U)),R=A.map((a,i)=>i).filter(i=>(A[i]&U)===U);for(let s=0;s<1<<L.length;s++){const adj=R.filter(j=>L.some((i,k)=>(s>>k&1)&&!(A[i]&~A[j]))).length;best=Math.max(best,pop(U)+pop(s)+R.length-adj)}}return best}
 function matrixWitness(A,p){const M=(1<<p)-1; if(A.some(a=>a===0||a===M))return true;let cover=0;for(const a of A)for(const b of A)if(!(a&~b))cover|=b&~a;return cover!==M}
 const matrixResults=[];for(const p of [2,3,4]){let g=new Array(2*p).fill(0);for(let i=0;i<p;i++)for(let j=0;j<p;j++)add(g,i,p+j);let hist={},witnesses=0,safe=null,checks=0;for(let t=0;t<1<<(p*p);t++){const A=Array.from({length:p},(_,i)=>(t>>(i*p))&((1<<p)-1));const f=augmented(g,(1<<p)-1,(x,u)=>(A[x]>>(u-p))&1);const a=p<=3?explicitRank(f):dpRank(f),b=formula(A,p);if(a!==b)throw Error("rank mismatch");const witness=matrixWitness(A,p);if(witness&&a<=p)throw Error("witness invalid");if(p<=3&&!witness)throw Error("small-square witness absent");checks++;witnesses+=witness?1:0;hist[a]=(hist[a]||0)+1;if(a===p&&!safe)safe=A}
 matrixResults.push({p,checks,witnesses,rankHistogram:hist,firstSafeRows:safe})}
 const G=new Array(8).fill(0);for(let x=0;x<3;x++)for(let u=3;u<6;u++)add(G,x,u);add(G,0,6);add(G,6,7);const X=7,full=255,a=explicitRank(G),cost=[0,99,99,99,99];for(let Z=0;Z<=full;Z++){const r=explicitRank(G,full^Z);for(let k=1;k<=a-r;k++)cost[k]=Math.min(cost[k],pop(Z))}
 const close=S=>bits(S,8).reduce((z,i)=>z|G[i],S);let locked=0,cuts=0,c4Locks=0;for(let P=X;;P=(P-1)&X){for(let Q=full^X;;Q=(Q-1)&(full^X)){if(explicitRank(G,Q)===pop(Q)){const K=P|Q,r=explicitRank(G,K),n=pop(close(K));if(r<a&&n<cost[r+1]){locked++;for(let A=P;;A=(A-1)&P){for(let D=Q;;D=(D-1)&Q){let e=bits(A,8).reduce((s,i)=>s+pop(G[i]&D),0);if(e<2*(pop(A)+pop(D)-r))throw Error("uniform cut failed");cuts++;if(!D)break}if(!A)break}}if(pop(P)===2&&pop(Q)===2&&bits(P,8).every(x=>(G[x]&Q)===Q)&&n<cost[3])c4Locks++}if(!Q)break}if(!P)break}
 const es=[];for(const x of bits(X,8))for(const u of bits(full^X,8))if(G[x]>>u&1)es.push([x,u]);let hist={};for(let t=0;t<1<<es.length;t++){const c=(x,u)=>(t>>es.findIndex(([v,w])=>v===x&&w===u))&1;const f=augmented(G,X,c);const r=explicitRank(f);if(r<=a)throw Error("safe strict example");hist[r]=(hist[r]||0)+1}
 const rows=[1,2,5,11],g4=new Array(8).fill(0);for(let x=0;x<4;x++)for(let u=4;u<8;u++)add(g4,x,u);
 return {scope:"Finite audit only. Independent explicit subset rank (p<=3 and strict example), deletion DP (p=4), and row-inclusion formula compared on all square matrices; deletion costs and every local uniform capacity cut checked in connected example.",matrixResults,safe4:{rows,rank:explicitRank(augmented(g4,15,(x,u)=>(rows[x]>>(u-4))&1))},strict:{rank:a,costs:cost,closedK33:pop(close(63)),lockedUniformPools:locked,capacityCuts:cuts,c4Locks,signings:1<<es.length,rankHistogram:hist},passed:true}
}
console.log(JSON.stringify(audit(), null, 2));
