function replay(first,second){
 const sq=(a,b=[0,0])=>{let x=a[0]-b[0],y=a[1]-b[1],t=(2*x-y)**2+3*y*y;if(t%4)throw Error("norm");return t/4},mod=(x,p)=>(x%p+p)%p,key=a=>JSON.stringify(a),gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a};
 const six=([x,y])=>[[x,y],[-y,x-y],[-x+y,-x],[-x,-y],[y,y-x],[x-y,x]];
 const canon=a=>six(a).map(key).sort()[0];
 let rows=[],edges=0,orbitPairs=0,traceChecks=0,radialLocks=0,exactPalettes=0;
 function run(row,A,B,expected,kind,palette){
  let S=new Set(A.map(key)),T=new Set(B.map(key));if(S.size!==row.n||T.size!==row.n||[...S].some(x=>T.has(x)))throw Error("not balanced");
  let R2=0;for(let [points,labels] of [[A,S],[B,T]])for(let a of points){R2=Math.max(R2,sq(a));if(!six(a).every(b=>labels.has(key(b))))throw Error("not invariant");
   for(let i=0;i<row.ps.length;i++){let p=row.ps[i],[u,v]=row.roots[i],x=mod(a[0]+u*a[1],p),y=mod(a[0]+v*a[1],p),[X,Y]=row.sets[i];if(X.includes(x)===Y.includes(y))throw Error("strip membership")}
  }
  if(kind==="adaptive"&&R2>row.radiusCap2||R2>=row.P)throw Error("radius");
  for(let i=0;i<row.ps.length;i++){let p=row.ps[i],[u,v]=row.roots[i],[X,Y]=row.sets[i];if(u===v||mod(u*u+u+1,p)||mod(v*v+v+1,p)||X.length!==row.qs[i]||Y.length!==row.qs[i]||new Set(X).size!==X.length||new Set(Y).size!==Y.length||X.includes(0)||Y.includes(0))throw Error("local");
    for(let z of X)if(!X.includes(mod(z*(1+u),p)))throw Error("X unit");for(let z of Y)if(!Y.includes(mod(z*(1+v),p)))throw Error("Y unit");
  }
  let freq=new Map;for(let b of B)for(let a of A){let L=sq(a,b);freq.set(L,(freq.get(L)||0)+1);edges++}
  let labels=[...freq.keys()].sort((a,b)=>a-b);if(labels.length!==expected||labels[0]===0||labels.reduce(gcd,0)!==1||row.ps.some(p=>!labels.some(L=>L%p===0)))throw Error("palette/gcd/active");
  if(palette&&JSON.stringify(labels)!==JSON.stringify(palette))throw Error("label mismatch");if(palette)exactPalettes++;
  if([...freq.values()].some(x=>x%6))throw Error("orbit edge divisibility");
  const reps=A=>[...new Set(A.map(canon))].map(JSON.parse);
  let a=reps(A),b=reps(B),fingerprints=new Map,types={3:0,4:0,6:0};
  for(let z of a)for(let w of b){
   let raw=six(w).map(v=>sq(z,v)),s=[...new Set(raw)].sort((x,y)=>x-y),c=sq(z)+sq(w),prod=sq(z)*sq(w);if(![3,4,6].includes(s.length))throw Error("type");types[s.length]++;orbitPairs++;
   let delta=raw.map(L=>L-c);if(delta.reduce((a,b)=>a+b,0)!==0||delta.reduce((a,b)=>a+b*b,0)!==12*prod)throw Error("trace moments");traceChecks++;
   if(s[0]+s.at(-1)!==2*c||s.some(L=>!s.includes(2*c-L)))throw Error("reflection");
   let recovered=s.length===6?s.reduce((a,L)=>a+(L-c)**2,0)/12:s.length===3?(s.at(-1)-c)**2/3:(s.at(-1)-c)**2/4;
   if(recovered!==prod)throw Error("norm fingerprint");
   let f=JSON.stringify(s),rad=[sq(z),sq(w)].sort((a,b)=>a-b).join(",");if(fingerprints.has(f)&&fingerprints.get(f)!==rad)throw Error("radial lock");if(fingerprints.has(f))radialLocks++;fingerprints.set(f,rad);
  }
  return {si:row.si,n:row.n,kind,K:labels.length,R2,types,distinctLocalPalettes:fingerprints.size}
 }
 for(let x of first.rows){rows.push(run(x,x.initialA,x.initialB,x.initialK,"initial",null),run(x,x.A,x.B,x.K,"fixed",x.palette))}
 for(let x of second.rows){rows.push(run(x,x.A,x.B,x.K,"adaptive",x.palette))}
 // Independent exhaustive small quotient tests: brute force S,T vs graph components.
 let cases=0,feasible=0,seed=4241;let rnd=n=>{seed=(Math.imul(seed,1103515245)+12345)>>>0;return seed%n};
 function brute(g,q,E){let X=[];for(let m=0;m<(1<<g);m++){let c=0;for(let i=0;i<g;i++)c+=(m>>i)&1;if(c===q)X.push(m)}
  return X.some(x=>X.some(y=>E.every(([i,j])=>((x>>i)&1)!==((y>>j)&1))));
 }
 function graph(g,q,E){let h=g+1,adj=Array.from({length:2*h},()=>[]);for(let [i,j] of E){adj[i].push(h+j);adj[h+j].push(i)}
  let seen=new Set,states=[[0,0]];for(let i=0;i<2*h;i++){if(seen.has(i))continue;let queue=[i],count=[0,0],zero=[false,false];seen.add(i);
   for(let u of queue){let t=+(u>=h),j=u%h;if(j===g)zero[t]=true;else count[t]++;for(let v of adj[u])if(!seen.has(v)){seen.add(v);queue.push(v)}}
   let next=new Map;for(let [a,b] of states){if(!zero[0]&&a+count[0]<=q)next.set((a+count[0])*(q+1)+b,[a+count[0],b]);if(!zero[1]&&b+count[1]<=q)next.set(a*(q+1)+b+count[1],[a,b+count[1]])}states=[...next.values()];
  }return states.some(([a,b])=>a===q&&b===q)
 }
 // Isolated vertices can be either selected or not; above graph orientations on isolated vertices exactly do this.
 for(let g of [1,2,3,5,6])for(let q=1;q<=g;q++)for(let t=0;t<96;t++){let E=[];for(let i=0;i<=g;i++)for(let j=0;j<=g;j++)if(rnd(19)<(t%10))E.push([i,j]);let a=brute(g,q,E),b=graph(g,q,E);if(a!==b)throw Error("component feasibility");cases++;if(a)feasible++}
 // Fixed compact (not strip-constrained) controls: complete unit orbits, balanced radial and alternating colorings.
 let controls=[];for(let n of [...new Set(second.rows.map(x=>x.n))]){let k=n/6,points=[];for(let x=-30;x<=30;x++)for(let y=-30;y<=30;y++)if((x||y)&&key([x,y])===canon([x,y]))points.push([x,y]);points.sort((a,b)=>sq(a)-sq(b)||key(a).localeCompare(key(b)));let z=points.slice(0,2*k);
   let pal=(a,b)=>new Set(a.flatMap(x=>b.flatMap(y=>six(y).map(w=>sq(x,w))))).size;
   controls.push({n,radial:pal(z.slice(0,k),z.slice(k)),alternating:pal(z.filter((x,i)=>i%2===0),z.filter((x,i)=>i%2===1)),R2:sq(z.at(-1))})
 }
 return {kind:"RESEARCH_ONLY",rows,edges,orbitPairs,traceChecks,radialLocks,exactPalettes,componentCases:cases,componentFeasible:feasible,controls}
}
const fs=require('fs');console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],'utf8')),JSON.parse(fs.readFileSync(process.argv[3],'utf8'))),null,2));
