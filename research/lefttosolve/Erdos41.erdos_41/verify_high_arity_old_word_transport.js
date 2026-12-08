const result = (function verify(){
 const stats={rows:0,triples:0,raw:0,offsetFamilies:0,nativeLabels:0,binChecks:0,words:0,degreeChecks:0,sameSumEdges:0,nativeEdges:0,nativeOnlyEdges:0,assignments:0,positiveRejections:0,reusedSites:0,averagingChecks:0};
 function ck(x,s){if(!x)throw Error(s)}
 function valid(A){A=[...new Set(A)];let S=new Set;for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){let z=A[i]+A[j]+A[k];ck(!S.has(z),"B3");S.add(z);stats.triples++}stats.rows++;return A}
 function gaps(A,H){let G=new Set;for(let x of A)for(let y of A)if(x>y&&x-y<=H)G.add(x-y);return G}
 function recordsCheck(R){for(let [u,rr] of R){let U=new Set;for(let r of rr){ck(r[0]+r[1]-r[2]-r[3]===u,"offset");for(let v of r){ck(!U.has(v),"same offset overlap");U.add(v)}stats.raw++}stats.offsetFamilies++}}
 for(let p of [11,17,23,31,41,53]){
  let q=BigInt(p),B=3n*q+1n,A=valid(Array.from({length:p},(_,i)=>{let x=BigInt(i);return 1n+x+B*(x*x%q)+B*B*(x*x*x%q)})).sort((x,y)=>x<y?-1:1);
  for(let H of [A[A.length-1]/3n,A[A.length-1]]){
   let G=gaps(A,H),small=A.filter(x=>x<=H),labels=new Map;for(let x of A)for(let y of A)if(x>y&&x-y<=H)for(let a of small)if(a!==y){let z=a+x-y;ck(z>=1n&&z<=2n*H,"label range");let n=(labels.get(z)||0)+1;ck(n<=2,"native label multiplicity");labels.set(z,n);stats.nativeLabels++}ck(BigInt(G.size*(small.length-1))<=4n*H,"gap cap");
   let X=A.filter((_,i)=>i%2===0),Y=A.filter((_,i)=>i%2===1),bins=new Map,shared=0,all=0;for(let x of X)for(let y of Y){let z=x+y,k=z/H;let r=bins.get(k)||[];r.push([z,x,y]);bins.set(k,r)}
   for(let r of bins.values())for(let i=0;i<r.length;i++)for(let j=i+1;j<r.length;j++){all++;if(r[i][1]===r[j][1]||r[i][2]===r[j][2])shared++}
   let K=X.length*Y.length,J=bins.size;ck((2*all+K)*J>=K*K,"bin Cauchy");ck(shared<=(X.length+Y.length)*G.size,"shared cap");stats.binChecks++;
   let R=new Map;for(let a of X.filter((_,i)=>i%2===0))for(let b of X.filter((_,i)=>i%2===1))for(let l of Y.filter((_,i)=>i%2===1))for(let c of Y.filter((_,i)=>i%2===0)){let u=a+l-b-c;if(u>0n&&u<=H){let r=R.get(u)||[];r.push([a,l,b,c]);R.set(u,r)}}recordsCheck(R);
  }
 }
 function cart(P){return P.reduce((ws,ps)=>ws.flatMap(w=>ps.map(x=>[...w,x])),[[]])}
 const sum=w=>w.reduce((s,x)=>s+x,0n),abs=x=>x<0n?-x:x;
 for(let d of [3,4,5]){
  let e=0;const basis=()=>64n**BigInt(++e);
  let second=Array.from({length:d},basis),first=Array.from({length:d},basis);
  if(d>=4)second[d-1]=sum(first)-sum(second.slice(0,d-1));
  let P=first.map((x,i)=>[x,second[i]]),W=cart(P),old=P.flat();
  if(d===3){let x=basis(),y=x+sum(first)-sum(second);old.push(x,y)}
  valid(old);stats.words+=W.length;
  let H=2n*BigInt(d)*old.reduce((a,b)=>a>b?a:b),G=gaps(old,H),ss=W.map(sum);
  function edge(i,j){let t=W[i].filter((x,k)=>x===W[j][k]).length,z=abs(ss[i]-ss[j]),same=z===0n,nat=z!==0n&&G.has(z)&&t>=d-3;return {adj:same||t>=d-2||nat,same,nat,only:nat&&t<d-2}}
  for(let i=0;i<W.length;i++){let deg=0,fs=0;for(let j=0;j<W.length;j++)if(i!==j){let a=edge(i,j);if(a.adj)deg++;if(a.same)fs++;if(i<j){stats.sameSumEdges+=Number(a.same);stats.nativeEdges+=Number(a.nat);stats.nativeOnlyEdges+=Number(a.only)}}ck(fs+1<=2**(d-3),"sum fibre");ck(deg<=2**(d-3)-1+d*(d-1)/2*4+choose(d,3)*2*G.size,"degree bound");stats.degreeChecks++}
  function choose(n,k){let x=1;for(let i=1;i<=k;i++)x=x*(n-i+1)/i;return x}
  // Select a nontrivial subset of words. Every sum has the same shared-driver palette.
  let ids=[0,W.length-1,1,2,4];let U=[...new Set(ids.map(i=>ss[i]))],Z=basis(),drivers=Array.from({length:6},basis),R=new Map,late=[...drivers];
  for(let s of U){let rr=[];for(let a of drivers){let b=basis(),l=basis(),c=a+l-b-Z-s;ck(c>0n,"positive planted");rr.push([a,l,b,c]);late.push(l,b,c)}R.set(Z+s,rr)}
  valid([...old,...late]);recordsCheck(R);
  let chosen=new Map,load=new Map,L=2;
  for(let i of ids){let f=new Set;for(let [j,r] of chosen)if(edge(i,j).adj)for(let v of r)f.add(v);for(let [v,n] of load)if(n>=L)f.add(v);let rr=R.get(Z+ss[i]),ok=rr.filter(r=>r.every(v=>!f.has(v)));ck(rr.length-ok.length<=f.size,"forbidden site bound");stats.positiveRejections+=rr.length-ok.length;ck(ok.length>0,"greedy candidate");let r=ok[0];for(let v of r)load.set(v,(load.get(v)||0)+1);chosen.set(i,r);stats.assignments++}
  for(let [i,r] of chosen)for(let [j,t] of chosen)if(i<j){ck(r!==t,"distinct record");if(edge(i,j).adj)ck(r.every(v=>!t.includes(v)),"disjoint witnesses")}
  for(let n of load.values()){ck(n<=L,"load");if(n>1)stats.reusedSites++}
 }
 // Exact averaging identities with small integer abstract grids and popular palettes.
 for(let d of [3,4,5]){let H=100,W=cart(Array.from({length:d},(_,i)=>[i+1,i+2].map(BigInt))).map(w=>Number(sum(w))),B=[new Set([10,20,30,40,50,60,70,80]),new Set([11,21,31,41,51,61,71,81]),new Set([12,22,32,42,52,62,72,82])];let Z=Array.from({length:149},(_,i)=>i-49),tot=0;for(let s of W)for(let b of B){ck(Z.filter(z=>b.has(z+s)).length===b.size,"averaging");tot+=b.size;stats.averagingChecks++}let obs=0,good=0;for(let z of Z){let c=W.map(s=>B.filter(b=>b.has(z+s)).length),n=c.reduce((a,b)=>a+b,0);obs+=n;if(400*n>=8*W.length*B.length){good++;ck(c.filter(x=>800*x>=8*B.length).length*800>=8*W.length,"good words")}}ck(obs===tot,"total averaging");ck(good>=4,"good bases")}
 ck(stats.raw>0&&stats.sameSumEdges>0&&stats.nativeOnlyEdges>0&&stats.positiveRejections>0,"nonvacuous");return stats
})();
console.log(JSON.stringify(result));
