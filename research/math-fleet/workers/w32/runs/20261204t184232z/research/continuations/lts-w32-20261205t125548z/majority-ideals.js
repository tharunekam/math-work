function majorityExperiment(){
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
  const norm=([x,y])=>x*x+y*y;
  const key=p=>p.join(",");
  const gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a};
  const primes=[[5,13,101],[5,101,1009],[5,13,41,101,109],[5,17,101,257,1009],[13,17,41,257,269],[5,13,17,41,101,109,257]];
  const sizes=[8,16,32,64,128];
  function split(p){for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b))return [a,b]}throw Error("not split")}
  function tags(ps,flip){let out=[];const k=(ps.length+1)/2;for(let mask=0;mask<1<<ps.length;mask++){if(mask.toString(2).replace(/0/g,"").length!==k)continue;let g=[1,0];for(let i=0;i<ps.length;i++)if(mask>>i&1){let q=split(ps[i]);if(flip&&(i%2))q[1]=-q[1];g=mul(g,q)}out.push({mask,g})}return out.sort((a,b)=>norm(a.g)-norm(b.g)||a.mask-b.mask)}
  function candidates(tag,n,parity,tie){let R=Math.ceil(Math.sqrt(4*n))+3,arr=[];for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++){let p=mul(tag.g,[x,y]);if(((p[0]+p[1])%2+2)%2===parity)arr.push({p,mask:tag.mask})}
    arr.sort((a,b)=>norm(a.p)-norm(b.p)+0 || tie*(a.p[0]-b.p[0])||a.p[1]-b.p[1]);assert(arr.length>=n&&norm(arr[n-1].p)<norm(tag.g)*(R+1)**2,"incomplete nearest list");return arr.slice(0,n)}
  function select(ts,n,parity,mode,tie){let lists=ts.map(t=>candidates(t,n,parity,tie));let got=[],seen=new Set();let add=q=>{let k=key(q.p);if(!seen.has(k)){seen.add(k);got.push(q)}};
    if(mode==="nearest"){let all=lists.flat().sort((a,b)=>norm(a.p)-norm(b.p)||tie*(a.p[0]-b.p[0])||a.p[1]-b.p[1]||a.mask-b.mask);for(let q of all){add(q);if(got.length===n)break}}
    else {let at=lists.map(()=>0);while(got.length<n){for(let i=0;i<lists.length&&got.length<n;i++){while(at[i]<n&&seen.has(key(lists[i][at[i]].p)))at[i]++;if(at[i]<n)add(lists[i][at[i]++]);}assert(got.length>0,"empty")}}
    assert(got.length===n&&seen.size===n,"wrong population");return got}
  function check(A,B,ps,baseline=false){let vals=new Map(),diff=new Set(),common=0;
    for(let a of A)for(let b of B){let x=a.p[0]-b.p[0],y=a.p[1]-b.p[1],d=x*x+y*y;assert(Number.isSafeInteger(d)&&d>0,"unsafe distance");if(!baseline){let shared=a.mask&b.mask;assert(shared!==0,"no shared ideal");for(let i=0;i<ps.length;i++)if(shared>>i&1)assert(d%ps[i]===0,"not divisible")}vals.set(d,(vals.get(d)||0)+1);diff.add(x+","+y)}
    for(let d of vals.keys())common=gcd(common,d);
    // Independent exact arithmetic, using expanded norm and BigInt dot product, not difference norm.
    let aa=A.map(a=>a.p.map(BigInt)),bb=B.map(b=>b.p.map(BigInt)),v2=new Map();
    for(let [x,y] of aa)for(let [u,v] of bb){let d=x*x+y*y+u*u+v*v-2n*(x*u+y*v);let k=Number(d);v2.set(k,(v2.get(k)||0)+1)}
    assert(v2.size===vals.size&&[...vals].every(([d,c])=>v2.get(d)===c),"independent spectrum mismatch");
    return {count:vals.size,vectorCount:diff.size,gcd:common,maxMultiplicity:Math.max(...vals.values()),height:Math.max(...A.concat(B).map(a=>norm(a.p))),spectrum:[...vals].sort((a,b)=>a[0]-b[0])}}
  let results=[],winners=[],baseline={};for(let n of sizes){let A=select([{mask:1,g:[1,0]}],n,0,"nearest",1),B=select([{mask:1,g:[1,0]}],n,1,"nearest",-1);baseline[n]=check(A,B,[],true).count}
  for(let ps of primes)for(let n of sizes){let best=null;for(let flip of [0,1])for(let mode of ["nearest","quota"])for(let tie of [1,-1]){let ts=tags(ps,flip),A=select(ts,n,0,mode,tie),B=select(ts,n,1,mode,-tie);let q=check(A,B,ps);let row={ps,n,flip,mode,tie,count:q.count,vectorCount:q.vectorCount,gcd:q.gcd,maxMultiplicity:q.maxMultiplicity,height:q.height,baseline:baseline[n],tagsA:new Set(A.map(a=>a.mask)).size,tagsB:new Set(B.map(b=>b.mask)).size};results.push(row);if(!best||row.count<best.count){best={...row,A,B,spectrum:n<=32?q.spectrum:undefined}}}
    winners.push(best)}
  return {baseline,results,winners,method:"All actual n^2 cross pairs, exact Number safe-integer plus independent BigInt expanded-dot-product multiplicity recount for every scope. Exact nearest tag prefixes; quotas round-robin. No global optimality claim."}
}
console.log(JSON.stringify(majorityExperiment(),null,2));
