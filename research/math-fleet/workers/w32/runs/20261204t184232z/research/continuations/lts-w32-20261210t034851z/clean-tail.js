function tailExperiment(){
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],add=([a,b],[c,d])=>[a+c,b+d],N=([a,b])=>a*a+b*b,mod=(x,p)=>(x%p+p)%p,assert=(v,m)=>{if(!v)throw Error(m)},gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},K=a=>a.join(",");
const prime=p=>{if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true},block=(n,k)=>{let a=[];for(let p=n;a.length<k;p++)if(p%4===1&&prime(p))a.push(p);return a},gauss=p=>{for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b))return [BigInt(a),BigInt(b)]}throw Error("split")};
let seed=3918492;const rnd=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*m)};
let results=[],totals={configs:0,pairs:0,primeResidueTests:0,tailProfiles:0,diagonalCompletions:0,rootTests:0,cleanCompletions:0};
for(let [sizes,starts,H] of [[[5,2,2],[29,2000,20000],2],[[7,3,2,2],[29,6000,25000,60000],3],[[9,2,2,2,2],[41,12000,30000,80000,300000],3]]){
 const blocks=sizes.map((k,i)=>block(starts[i],k)),ps=blocks.flat().map(BigInt),gs=ps.map(p=>gauss(Number(p))),q=ps.reduce((a,p)=>a*p,1n),offsets=sizes.map((x,i)=>sizes.slice(0,i).reduce((a,b)=>a+b,0)),types=[];
 const units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
 const h=gs.map((g,i)=>gs.reduce((a,c,j)=>i===j?a:mul(a,c),[1n,0n]));
 const pmax=ps[sizes[0]-1];assert(sizes[0]>2*(sizes.length-1)&&ps[sizes[0]]>4n*BigInt(H*H)*pmax,"separation");
 function enumerate(i,t){if(i===sizes.length){types.push(t);return}for(let j=0;j<sizes[i];j++)enumerate(i+1,[...t,offsets[i]+j])}enumerate(0,[]);
 let profiles=[];function enProf(i,t){if(i===sizes.length){profiles.push(t);return}for(let j=0;j<sizes[i];j++)for(let k=j;k<sizes[i];k++)enProf(i+1,[...t,[offsets[i]+j,offsets[i]+k]])}enProf(1,[]);
 const roots=gs.map(([x,y],i)=>{let p=ps[i];let a=0n;for(;a<p;a++)if(mod(x-a*y,p)===0n)return a;throw Error("root")});
 for(let sample=0;sample<8;sample++){
 let cs=ps.map((p,i)=>i===0?2:i===1?1:1+rnd(H)),us=ps.map(()=>units[rnd(4)]),reps=h.map((z,i)=>mul(z,mul(us[i],[BigInt(cs[i]),0n])));
 let A=types.map(t=>t.reduce((s,i)=>add(s,reps[i]),[0n,0n]));
 let As=new Set(A.map(K));assert(As.size===A.length&&A.every(z=>!As.has(K([-z[0],-z[1]]))),"disjoint exact types");
 let cap=A.reduce((m,z)=>N(z)>m?N(z):m,0n),D=new Set(),V=new Set(),g=0n;
 for(let a of A)for(let b of A){let z=add(a,b),L=N(z);D.add(L);V.add(K(z));g=gcd(g,L);totals.pairs++}
 let lowerLabels=new Set(),badMax=0,cleanMin=Infinity;
 for(let profile of profiles){let tail=profile.reduce((s,[i,j])=>add(s,add(reps[i],reps[j])),[0n,0n]),omitted=[...new Set(profile.flat())],bad=new Map(omitted.map(i=>[i,0])),good=0;
 for(let i=0;i<sizes[0];i++){let z=add(tail,add(reps[i],reps[i])),L=N(z);assert(D.has(L),"attained");let ok=true;
 for(let p of omitted){let isDirty=L%ps[p]===0n;let conjugateDirty=mod(z[0]+roots[p]*z[1],ps[p])===0n;assert(isDirty===conjugateDirty,"conjugate test");totals.primeResidueTests++;if(isDirty){bad.set(p,bad.get(p)+1);ok=false}}
 if(ok){good++;lowerLabels.add(L);totals.cleanCompletions++}totals.diagonalCompletions++;
 }
 for(let x of bad.values()){assert(x<=1,"one bad first slot");totals.rootTests++;badMax=Math.max(badMax,x)}assert(good>=sizes[0]-2*(sizes.length-1),"tail completion");cleanMin=Math.min(cleanMin,good);totals.tailProfiles++;
 }
 assert(lowerLabels.size>=profiles.length,"tail lower count");
 assert(V.size===sizes.reduce((s,k)=>s*k*(k+1)/2,1),"vector formula");
 totals.configs++;
 results.push({blocks,H,cs,units:us.map(a=>a.map(String)),A:A.map(a=>a.map(String)),n:A.length,K:D.size,V:V.size,gcd:String(g),cap:String(cap),q:String(q),strictSubperiod:4n*cap<q,tailProfiles:profiles.length,goodTailLabels:lowerLabels.size,badMax,cleanMin})
 }
}
return {totals,results}
}
console.log(JSON.stringify(tailExperiment(),null,2));
