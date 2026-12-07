function replay(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const M0=2**22,mod=x=>(x%M0+M0)%M0;let root=0;for(let m=2;m<M0;m*=2){if((root*root-root+2)%(2*m)!==0)root+=m;assert((root*root-root+2)%(2*m)===0,"lift")}
 const v=x=>{if(!x)throw Error("zero");let k=0;while(x%2===0){x/=2;k++}return k};
 let seed=0x5e32da7b;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 const S={configurations:0,normChecks:0,slackGraphs:0,signClasses:0,nonisolatedComponents:0,orientedPathSteps:0,integerBudgetChecks:0,positiveLabelsCertified:0,configurationsCertified:0,newBeyondShortAndNearTerminal:0,maxClassPathVertices:0,maxResidueOrder:0,failures:0};
 function run(A){const n=A.length,R=A.map(([a,b])=>[mod(a+b*root),mod(a+b*(1-root))]);let amin=Infinity,bmin=Infinity,K=0,unit=0,D=0;const E=[],counts=new Map(),labels=new Map(),grades=new Map();
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=A[i][0]-A[j][0],b=A[i][1]-A[j][1],d=a*a+a*b+2*b*b,dx=mod(R[j][0]-R[i][0]),dy=mod(R[j][1]-R[i][1]),l=v(dx),r=v(dy);assert(l+r===v(d),"norm");amin=Math.min(amin,l);bmin=Math.min(bmin,r);D=Math.max(D,d);K=Math.max(K,l+r);E.push({i,j,d,dx,dy,l,r});counts.set(d,(counts.get(d)||0)+1);S.normChecks++}K-=amin+bmin;
 const G=new Map();
 for(const e of E){const k=e.l+e.r-amin-bmin,x=e.l-amin,slack=K-k;if(!labels.has(e.d))labels.set(e.d,{k,s:new Set});labels.get(e.d).s.add(x);if(!grades.has(k))grades.set(k,new Set);grades.get(k).add(x);if(k===0)unit=Math.max(unit,e.d);if(slack<2)continue;const r=Math.floor(slack/2)+1,M=2**r,q=M/4;assert(e.l+r<=22&&e.r+r<=22,"precision");const u=e.dx/2**e.l%M,w=e.dy/2**e.r%M;assert(u%2===1&&w%2===1,"odd");const c=Math.min(u,M-u);assert(c%2===1&&c<2*q,"class");const key=e.d+":"+x;if(!G.has(key))G.set(key,{M,q,classes:new Map,m:0});const g=G.get(key);g.m++;if(!g.classes.has(c))g.classes.set(c,new Map);const adj=g.classes.get(c);if(!adj.has(e.i))adj.set(e.i,[]);if(!adj.has(e.j))adj.set(e.j,[]);adj.get(e.i).push({z:e.j,u,w});adj.get(e.j).push({z:e.i,u:M-u,w:M-w})}
 assert(unit>0&&counts.get(unit)<=n,"unit");let cert=false;const old=unit!==D||[...grades].some(([k,g])=>k>0&&g.size===1)||[...labels].some(([d,l])=>l.k>0&&((l.k+1>=K&&l.s.size<=2)||(K-l.k<=3&&l.s.size===1)));
 for(const g of G.values()){const {M,q,classes}=g;S.slackGraphs++;S.maxResidueOrder=Math.max(S.maxResidueOrder,M);assert(classes.size<=q,"class count");
 for(const adj of classes.values()){S.signClasses++;let m=0;for(const ns of adj.values()){assert(ns.length<=2,"class degree");m+=ns.length}m/=2;const seen=new Set;for(const [i,ns] of adj){if(seen.has(i))continue;const C=[i];seen.add(i);let deg=0;for(let at=0;at<C.length;at++){const j=C[at],nn=adj.get(j);deg+=nn.length;for(const e of nn)if(!seen.has(e.z)){seen.add(e.z);C.push(e.z)}}assert(C.length<=M&&deg===2*(C.length-1),"path component");S.nonisolatedComponents++;S.maxClassPathVertices=Math.max(S.maxClassPathVertices,C.length);let at=C.find(j=>adj.get(j).length===1),prev=-1,dir=null,steps=0;assert(at!==undefined,"path endpoint");while(true){const e=adj.get(at).find(o=>o.z!==prev);if(!e)break;if(dir===null)dir=[e.u,e.w];else assert(e.u===dir[0]&&e.w===dir[1],"oriented class");prev=at;at=e.z;steps++;S.orientedPathSteps++}assert(steps===C.length-1,"walk count")}
 assert(m<=n-Math.ceil(n/M),"class edge budget")}
 assert(g.m<=q*(n-Math.ceil(n/M))&&4*g.m<=(M-1)*n,"split edge budget");S.integerBudgetChecks++}
 for(const [d,l] of labels){const slack=K-l.k;if(slack<2)continue;const M=2**(Math.floor(slack/2)+1),q=M/4,ub=l.s.size*q*(n-Math.ceil(n/M));assert(counts.get(d)<=ub,"label integer bound");if(l.k>0&&ub<=n){S.positiveLabelsCertified++;cert=true}}
 if(cert){assert([...counts.values()].filter(c=>c<=n).length>=2,"two rare");S.configurationsCertified++;if(!old)S.newBeyondShortAndNearTerminal++}S.configurations++;
 }
 const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);for(let mask=0;mask<1<<grid.length;mask++){const A=grid.filter((_,i)=>mask>>i&1);if(A.length>=5&&A.length<=10)run(A)}
 for(let t=0;t<10000;t++){const n=5+rand(24),A=[],seen=new Set;while(A.length<n){let a=rand(37)-18,b=rand(37)-18;if(t%4===1){a*=2;b*=2}if(t%4===2){a*=4;b*=2}if(t%4===3){a=2*a+A.length%2;b=2*b+A.length%2}const k=a+","+b;if(!seen.has(k)){seen.add(k);A.push([a,b])}}run(A)}
 return S;
}
console.log(JSON.stringify(replay(),null,2));
