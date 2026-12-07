function replay(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const M=2**22, mod=x=>(x%M+M)%M; let root=0;
 for(let m=2;m<M;m*=2){if((root*root-root+2)%(2*m)!==0)root+=m;assert((root*root-root+2)%(2*m)===0,"lift")}
 const v=x=>{if(!x)throw Error("zero chart");let k=0;while(x%2===0){x/=2;k++}return k};
 let seed=0x5e32da7b;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 const S={configurations:0,normChecks:0,splitGraphs:0,degreeChecks:0,wedgeParityChecks:0,shortGraphs:0,shortComponents:0,shortEdges:0,pathFourVertices:0,positiveSingleSplitShortLabels:0,configurationsWithPositiveShortSingleSplit:0,newBeyondPriorTwoRankLabelCriterion:0,mod16UnitPairs:0,mod16FourCycleCandidates:0,failures:0};
 function run(A){const n=A.length,R=A.map(([a,b])=>[mod(a+b*root),mod(a+b*(1-root))]);let amin=Infinity,bmin=Infinity,D=0;const E=[],counts=new Map;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=A[i][0]-A[j][0],b=A[i][1]-A[j][1],d=a*a+a*b+2*b*b,x=v(mod(R[i][0]-R[j][0])),y=v(mod(R[i][1]-R[j][1]));assert(x+y===v(d),"norm");amin=Math.min(amin,x);bmin=Math.min(bmin,y);D=Math.max(D,d);E.push({i,j,d,x,y});counts.set(d,(counts.get(d)||0)+1);S.normChecks++}
 let K=0,unit=0;const G=new Map(),labels=new Map,grade=new Map,edge=new Map;
 for(const e of E){e.x-=amin;e.y-=bmin;e.k=e.x+e.y;K=Math.max(K,e.k);if(e.k===0)unit=Math.max(unit,e.d);edge.set(e.i*n+e.j,e);edge.set(e.j*n+e.i,e);const key=e.d+":"+e.x;if(!G.has(key))G.set(key,{d:e.d,k:e.k,x:e.x,adj:Array.from({length:n},()=>[]),m:0});const g=G.get(key);assert(g.k===e.k,"rank");g.adj[e.i].push(e.j);g.adj[e.j].push(e.i);g.m++;if(!labels.has(e.d))labels.set(e.d,{k:e.k,s:new Set});labels.get(e.d).s.add(e.x);if(!grade.has(e.k))grade.set(e.k,new Set);grade.get(e.k).add(e.x)}
 assert(unit>0&&counts.get(unit)<=n,"unit");
 let cert=false,previous=unit!==D||[...grade].some(([k,g])=>k>0&&g.size===1)||[...labels].some(([d,l])=>l.k>0&&l.k+1>=K&&l.s.size<=2);
 for(const g of G.values()){const slack=K-g.k,cap=2**Math.floor(slack/2);S.splitGraphs++;
 for(let i=0;i<n;i++){const ns=g.adj[i];assert(ns.length<=cap,"equal-product degree");S.degreeChecks++;for(let a=0;a<ns.length;a++)for(let b=a+1;b<ns.length;b++){const q=edge.get(ns[a]*n+ns[b]);assert(q.k>=g.k+2&&(q.k-g.k)%2===0,"wedge parity");S.wedgeParityChecks++}}
 if(slack<=3){S.shortGraphs++;S.shortEdges+=g.m;const visited=new Set;for(let i=0;i<n;i++){if(visited.has(i))continue;const q=[i];visited.add(i);let degree=0;for(let at=0;at<q.length;at++){const j=q[at];degree+=g.adj[j].length;for(const z of g.adj[j])if(!visited.has(z)){visited.add(z);q.push(z)}}assert(q.length<=4&&degree===2*(q.length-1),"short forest");S.shortComponents++;if(q.length===4)S.pathFourVertices++}assert(4*g.m<=3*n,"component budget")}
 }
 for(const [d,l] of labels)if(l.k>0&&K-l.k<=3&&l.s.size===1){assert(counts.get(d)*4<=3*n,"label budget");S.positiveSingleSplitShortLabels++;cert=true}
 if(cert){assert([...counts.values()].filter(c=>c<=n).length>=2,"two rare");S.configurationsWithPositiveShortSingleSplit++;if(!previous)S.newBeyondPriorTwoRankLabelCriterion++}S.configurations++;
 }
 const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);for(let mask=0;mask<1<<grid.length;mask++){const A=grid.filter((_,i)=>mask>>i&1);if(A.length>=5&&A.length<=10)run(A)}
 for(let t=0;t<10000;t++){const n=5+rand(24),A=[],seen=new Set;while(A.length<n){let a=rand(37)-18,b=rand(37)-18;if(t%4===1){a*=2;b*=2}if(t%4===2){a*=4;b*=2}if(t%4===3){a=2*a+A.length%2;b=2*b+A.length%2}const k=a+","+b;if(!seen.has(k)){seen.add(k);A.push([a,b])}}run(A)}
 const odd=Array.from({length:8},(_,i)=>2*i+1);for(const a of odd)for(const b of odd){const dirs=[];for(const c of odd)for(const d of odd)if((c*d-a*b)%16===0){S.mod16UnitPairs++;if((c-a)%4===0){assert((d-b)%4===0,"other residue");assert((a*d+b*c-2*a*b)%16===0,"mixed residue");dirs.push([c,d])}}for(const [c,d] of dirs)for(const [e,f] of dirs)for(const [g,h] of dirs){S.mod16FourCycleCandidates++;assert((a+c+e+g)%16!==0||(b+d+f+h)%16!==0,"four cycle")}}
 return S
}
console.log(JSON.stringify(replay(),null,2));
