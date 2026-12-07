// Exact combinatorial and split-quadratic-field replay.
function replay(){
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const pc=x=>{let c=0;while(x){c+=x&1;x>>>=1}return c};
 const L=2048,F=Array(L+1).fill(0);for(let n=1;n<=L;n++)F[n]=F[n-1]+pc(n-1);
 let splitChecks=0;for(let n=2;n<=L;n++){let best=0;for(let a=1;a<n;a++){let b=n-a,t=F[a]+F[b]+Math.min(a,b);assert(t<=F[n],"cut recurrence");best=Math.max(best,t);splitChecks++}assert(best===F[n],"sharp recurrence")}
 const v=x=>{if(!x)throw Error("zero");let k=0;while(x%2===0){x/=2;k++}return k};
 let sharpModels=0,sharpPairs=0;for(let n=2;n<=256;n++){let h=Math.ceil(Math.log2(n)),rev=x=>{let y=0;for(let j=0;j<h;j++){y=2*y+(x&1);x>>>=1}return y};let e=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){let k=v(a-b)+v(rev(a)-rev(b));assert(k<=h-1,"sharp bound");assert((k===h-1)===(pc(a^b)===1),"sharp hypercube");if(k===h-1)e++;sharpPairs++}assert(e===F[n],"sharp count");sharpModels++}
 const M=2**22;let root=0;for(let m=2;m<M;m*=2){if((root*root-root+2)%(2*m)!==0)root+=m;assert((root*root-root+2)%(2*m)===0,"lift")}
 const mod=x=>((x%M)+M)%M;let seed=0x5e32da7b;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 const S={splitChecks,sharpModels,sharpPairs,configs:0,normChecks:0,rankBounds:0,certified:0,newOverPrior:0,failures:0};
 function run(A){const n=A.length,R=A.map(([a,b])=>[mod(a+b*root),mod(a+b*(1-root))]);let amin=Infinity,bmin=Infinity,D=0;const edges=[],mult=new Map();
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=A[i][0]-A[j][0],b=A[i][1]-A[j][1],d=a*a+a*b+2*b*b,x=v(mod(R[i][0]-R[j][0])),y=v(mod(R[i][1]-R[j][1]));assert(x+y===v(d),"norm");amin=Math.min(amin,x);bmin=Math.min(bmin,y);D=Math.max(D,d);edges.push({d,x,y});mult.set(d,(mult.get(d)||0)+1);S.normChecks++}
 const levels=new Map(),labels=new Map();let K=0;
 for(const e of edges){e.x-=amin;e.y-=bmin;e.k=e.x+e.y;K=Math.max(K,e.k);if(!levels.has(e.k))levels.set(e.k,{max:0,types:new Set,labels:new Set,count:0});const g=levels.get(e.k);g.max=Math.max(g.max,e.d);g.types.add(e.x);g.labels.add(e.d);g.count++;if(!labels.has(e.d))labels.set(e.d,{k:e.k,types:new Set});const t=labels.get(e.d);assert(t.k===e.k,"label");t.types.add(e.x)}
 const unit=levels.get(0).max;assert(mult.get(unit)<=n,"unit rare");
 const gap=!([...levels.keys()].some(k=>k<K&&2*k>=K));
 const old=unit!==D||[...levels].some(([k,g])=>k>0&&g.types.size===1)||[...labels].some(([d,t])=>t.k>0&&t.k+1>=K&&t.types.size<=2)||gap;
 let cert=false;for(const [k,g] of levels){if(k+1<K)continue;assert(g.count<=F[n],"rank bound");S.rankBounds++;if(k>0&&g.labels.size*(n+1)>F[n]){assert([...g.labels].some(d=>mult.get(d)<=n),"label bound");cert=true}}
 if(cert){S.certified++;assert([...mult.values()].filter(c=>c<=n).length>=2,"two rare");if(!old)S.newOverPrior++}S.configs++;
 }
 const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);for(let mask=0;mask<1<<grid.length;mask++){const A=grid.filter((_,i)=>mask>>i&1);if(A.length>=5&&A.length<=10)run(A)}
 for(let t=0;t<10000;t++){const n=5+rand(24),A=[],seen=new Set;while(A.length<n){let a=rand(37)-18,b=rand(37)-18;if(t%4===1){a*=2;b*=2}if(t%4===2){a*=4;b*=2}if(t%4===3){a=2*a+A.length%2;b=2*b+A.length%2}const k=a+","+b;if(!seen.has(k)){seen.add(k);A.push([a,b])}}run(A)}
 return S
}
console.log(JSON.stringify(replay(),null,2));
