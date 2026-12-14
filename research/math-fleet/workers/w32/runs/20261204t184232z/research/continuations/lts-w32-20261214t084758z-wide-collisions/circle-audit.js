function audit(input){
const sq=(a,b)=>{let x=a[0]-b[0],y=a[1]-b[1];return (x+y)**2-3*x*y},N=a=>sq(a,[0,0]),mod=(x,p)=>(x%p+p)%p,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const f=(k,r)=>{let s=Math.floor(k/r),e=k%r;return r*s*(s-1)/2+e*s};
let stats={rows:[],edges:0,fibers:0,nontrivial:0,exactProducts:0,strict:0,strictInstances:[],maxFiber:0,capChecks:0,localCounts:0};
for(let row of input.rows){
let {A,B,n,ps,qs,roots,sets,palette,radius2}=row;
if(new Set([...A,...B].map(z=>z.join(","))).size!==2*n||A.length!==n||B.length!==n)throw Error("disjointness");
let P=ps.reduce((a,b)=>a*b,1),W=[...A,...B];if(Math.max(...W.map(N))!==radius2||4*radius2>=P)throw Error("radius");
let eligible=ps.map((p,i)=>{let S=new Set(sets[i][0]),T=new Set(sets[i][1]);if(S.size!==qs[i]||T.size!==qs[i])throw Error("width");let [u,v]=roots[i];if(mod(u*u+u+1,p)||mod(v*v+v+1,p)||u===v)throw Error("roots");let a=[];for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(S.has(x)!==T.has(y))a.push([x,y]);for(let [x,y] of W)if(S.has(mod(x+u*y,p))===T.has(mod(x+v*y,p)))throw Error("eligibility");return a;});
const pal=new Set;for(let a of A)for(let b of B){pal.add(sq(a,b));stats.edges++}
let actual=[...pal].sort((a,b)=>a-b);if(JSON.stringify(actual)!==JSON.stringify(palette)||actual.reduce(gcd,0)!==1||ps.some(p=>!actual.some(L=>L%p===0)))throw Error("palette");
let strict=0,fibers=0,mx=0,best=null;
for(let [C,E] of [[A,B],[B,A]])for(let a of C){
 let local=ps.map((p,i)=>{let [u,v]=roots[i],ax=mod(a[0]+u*a[1],p),ay=mod(a[0]+v*a[1],p),counts=Array(p).fill(0);for(let [x,y] of eligible[i])counts[mod((x-ax)*(y-ay),p)]++;return counts;});
 let m=new Map;for(let b of E){let L=sq(a,b);if(!m.has(L))m.set(L,[]);m.get(L).push(b)}
 for(let [L,targets] of m){
  let k=targets.length;stats.fibers++;fibers++;mx=Math.max(mx,k);stats.maxFiber=Math.max(stats.maxFiber,k);
  let rs=ps.map((p,i)=>local[i][L%p]);if(rs.some(x=>x===0))throw Error("attained residue absent");stats.localCounts+=ps.length;
  const low=t=>ps.reduce((v,p,i)=>v*BigInt(p)**BigInt(L%p?2*f(t,rs[i]):qs[i]===1?t*(t-1)/2:f(t,2)),1n);
  const upperCircle=t=>BigInt(t)**BigInt(t)*BigInt(L)**BigInt(t*(t-1)/2);
  const upperDiameter=t=>BigInt(Math.min(4*radius2,4*L))**BigInt(t*(t-1)/2);
  if(k>=2){stats.nontrivial++;let product=1n;for(let i=0;i<k;i++)for(let j=0;j<i;j++)product*=BigInt(sq(targets[i],targets[j]));let v=low(k);if(product%v||product>upperCircle(k)||product>upperDiameter(k))throw Error("exact circle product failure");stats.exactProducts++}
  // Exact comparison, with explicit finite search ceiling; a failure at t excludes all larger subsets.
  let capC=Math.min(n,12),capD=capC;
  for(let t=k+1;t<=Math.min(n,12);t++){stats.capChecks++;let v=low(t);if(v>upperDiameter(t)&&capD===Math.min(n,12))capD=t-1;if((v>upperCircle(t)||v>upperDiameter(t))&&capC===Math.min(n,12))capC=t-1;if(capD<Math.min(n,12)&&capC<Math.min(n,12))break;}
  if(capC<capD){strict++;stats.strict++;if(!best||capD-capC>best.capD-best.capC){best={pin:a,L,k,rs,capC,capD,targets,lowerAtFailure:low(capC+1).toString(),circleAtFailure:upperCircle(capC+1).toString(),diameterAtFailure:upperDiameter(capC+1).toString()}}}
 }
}
stats.rows.push({si:row.si,seed:row.seed,n,K:actual.length,fibers,maxFiber:mx,strict,best});if(best)stats.strictInstances.push(best);
}
return stats;
}
const fs=require('fs'); console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
