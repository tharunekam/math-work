// Reproduce with node. All counts are exact integers in the safe range.
function replay(){
 const choose=(n,k)=>{if(k<0||k>n)return 0;let z=1;for(let i=1;i<=k;i++)z=z*(n-i+1)/i;return z};
 const subsets=(a,k)=>k===0?[[]]:k>a.length?[]:a.flatMap((x,i)=>subsets(a.slice(i+1),k-1).map(s=>[x,...s]));
 const range=n=>Array.from({length:n},(_,i)=>i), U=range(7), V=range(6), roots=range(3), pairs=subsets(roots,2);
 const intersection=(a,b)=>a.filter(x=>b.includes(x)).length;
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const slots=roots.map(i=>roots.filter(j=>j!==i));
 const row=(i,p,q)=>Object.fromEntries([[slots[i][0],p],[slots[i][1],q]]);
 const partitions=[];for(const p of subsets(U,3))for(const q of subsets(U.filter(x=>!p.includes(x)),3))partitions.push([p,q]);
 const pairScore=(r,i,j)=>{const x=3-i-j,A=r[i][j],B=r[j][i],C=r[i][x],D=r[j][x],o=intersection(A,B),cross=intersection(A,D)+intersection(C,B),m=intersection(C,D);
   return {outside:27+12*o+choose(o,2),inside:9+4*o+2*cross+3*m,o,cross,m}};
 const mixedScore=(r,j)=>{const [i,k]=slots[j],o=intersection(r[i][j],r[k][j]);return 105-8*Math.max(0,o-1)};
 const score=r=>{let equal=0,mixed=0;for(const [i,j] of pairs){const p=pairScore(r,i,j);equal+=36*(p.outside+p.inside)}for(const j of roots)mixed+=mixedScore(r,j);return {equal,mixed,total:equal+108+3*mixed+4}};
 const a=[0,1,2],b=[3,4,5];
 let best=-1,optima=0,cases=0,hist={};
 for(const [c,d] of partitions)for(const [e,f] of partitions){const r=[row(0,a,b),row(1,c,d),row(2,e,f)],s=score(r).total;cases++;hist[s]=(hist[s]||0)+1;if(s>best){best=s;optima=1}else if(s===best)optima++}
 const old=[row(0,a,b),row(1,a,b),row(2,b,a)], witness=[row(0,a,b),row(1,a,[3,4,6]),row(2,[0,1,5],[3,4,6])];
 assert(cases===19600&&best===9865&&optima===27,"partition enumeration");
 assert(score(old).total===9601&&score(witness).total===best,"witness");
 // Place each common outside colour at the same label position in both maps of the same target fibre.
 let maps=witness.map(x=>Object.fromEntries(Object.entries(x).map(([j,a])=>[j,a.slice()])));
 for(const x of roots){const [i,j]=slots[x],A=maps[i][x],B=maps[j][x],remaining=B.filter(z=>!A.includes(z));
   maps[j][x]=A.map(z=>B.includes(z)?z:remaining.shift());assert(intersection(A,B)===A.filter((z,k)=>z===maps[j][x][k]).length,"label alignment")}
 let equalDirect=[],equalChecks=0,t=6;
 const phys2=subsets(V,2),phys3=subsets(V,3),different=(s,L)=>new Set(s.map(v=>v%L)).size===s.length;
 for(const [i,j] of pairs){let x=3-i-j,oo=0,io=0;
   for(const I of phys2)for(const J of phys2){
     if(!different(I,3)||!different(J,3))continue;
     const blocked0=new Set([...J.map(v=>maps[i][j][v%3]),...I.map(v=>maps[j][i][v%3])]);
     for(const [u,v] of subsets(U,2))for(const y of V)for(const z of V){equalChecks++;if(!blocked0.has(u)&&!blocked0.has(v))oo++}
     for(const z of V)for(const u of U)for(const y of V){equalChecks++;if(!blocked0.has(u)&&u!==maps[i][x][z%3]&&u!==maps[j][x][z%3])io++}
   }
   const s=pairScore(witness,i,j);assert(oo*81===s.outside*t**6&&io*81===s.inside*t**6,"physical equal count");
   equalDirect.push({i,j,...s,outsidePhysical:oo,insidePhysical:io});
 }
 let choices=[1,0,0],pools=[],mixedDirect=[],poolChecks=0,mixedChecks=0;
 for(const j of roots){const i=choices[j],k=3-i-j;let best=-1,win;
  for(const P of subsets(U,3))for(const Q of subsets(U.filter(x=>!P.includes(x)),2)){
    poolChecks++;const s=63+8*intersection(P,maps[i][j])+9*intersection(Q,maps[k][j]);if(s>best){best=s;win={P,Q}}
  }
  assert(best===mixedScore(witness,j),"mixed row optimum");pools.push({j,threePartner:i,...win,score:best});
 }
 for(const j of roots)for(const i of slots[j]){
   const pool=pools[j].threePartner===i?pools[j].P:pools[j].Q,L=pool.length;let count=0;
   for(const I of phys2)for(const J of phys3){
     if(!different(I,L)||!different(J,3))continue;
     const blocked=new Set([...maps[i][j],...I.map(v=>pool[v%L])]);
     for(const u of range(8))for(const z of V){mixedChecks++;if(u===7||!blocked.has(u))count++}
   }
   const s=L===3?36+8*intersection(pool,maps[i][j]):27+9*intersection(pool,maps[i][j]);
   assert(count*972===s*t**6,"physical mixed count");mixedDirect.push({i,j,L,score972:s,count})
 }
 let triple222=0,triple222Checks=0,triple33=0,triple33Checks=0;
 for(const I of phys2)for(const J of phys2)for(const K of phys2){triple222Checks++;if([I,J,K].every(s=>different(s,3)))triple222++}
 for(const [i,j] of pairs)for(const I of phys3)for(const J of phys3){triple33Checks++;if(choices[i]===j&&choices[j]===i&&different(I,3)&&different(J,3))triple33++}
 assert(triple222*27===t**6&&triple33*729===t**6,"three-repeat and double triple counts");
 const phys=equalDirect.reduce((s,x)=>s+x.outsidePhysical+x.insidePhysical,0)+mixedDirect.reduce((s,x)=>s+x.count,0)+triple222+triple33;
 assert(phys*2916===best*t**6,"total witness");
 // Independent Vandermonde factorial-moment checks for general outside singleton tails.
 let generalCases=0,labelPairs=0;
 for(let L=2;L<=5;L++)for(let a=2;a<=L;a++)for(let O=0;O<=L;O++){
   const A=range(L),B=range(L).map(i=>L-O+i),N=2*L+1;
   for(let b=0;b<=N-2*a+a;b++){
     let direct=0;
     for(const X of subsets(A,a))for(const Y of subsets(B,a)){labelPairs++;direct+=choose(N-new Set([...X,...Y]).size,b)}
     let formula=0;for(let j=0;j<=Math.min(a,O);j++)formula+=choose(N-2*a,b-j)*choose(O,j)*choose(L-j,a-j)**2;
     assert(direct===formula,"Vandermonde count");generalCases++;
   }
 }
 return {status:"passed",method:"direct JavaScript execution, exact integer arithmetic; not Lean verification",cases,optima,best,old:score(old),witnessScore:score(witness),witness,maps,pools,poolChecks,equalDirect,equalChecks,mixedDirect,mixedChecks,triple222,triple222Checks,triple33,triple33Checks,physicalTotal:phys,generalCases,labelPairs,topScores:Object.entries(hist).sort((a,b)=>+b[0]-+a[0]).slice(0,10),groupCoefficient:"9865/2916",numerator:"14822660/27",lowerBound:"1482266/2699973",gain:"176/899991"};
}
console.log(JSON.stringify(replay(),null,2));
