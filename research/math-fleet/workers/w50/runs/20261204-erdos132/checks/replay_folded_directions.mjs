/* Exhaust the folded-direction argument on finite subsets and on large affine grids.
   Run: node replay_folded_directions.mjs. A pair of integer component squares
   encodes Q(s,t)=s²+sqrt(2)t² exactly, without a floating-point comparison. */
const check=(v,s)=>{if(!v)throw Error(s);};
const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;};
function direction(dx,dy,fold) {
  if(!dx)return "vertical";
  if(dx<0){dx=-dx;dy=-dy;}
  const g=gcd(dx,dy);
  return dx/g+","+((fold?Math.abs(dy):dy)/g);
}
const C={configurations:0,unorderedPairs:0,directionClasses:0,maximalEdges:0,
  maximalDegreeTwoChecks:0,sameSignInjections:0,noncollinearAlternatives:0,
  collinearAlternatives:0,largestSet:0,examples:[]};
function analyze(sites,name) {
  const n=sites.length, count=new Map(), groups=new Map(), slopes=new Set();
  const edges=[];
  for(let i=0;i<n;i++) for(let j=0;j<i;j++) {
    const dx=sites[i][0]-sites[j][0],dy=sites[i][1]-sites[j][1],f=direction(dx,dy,true),s=direction(dx,dy,false);
    const label=dx*dx+","+dy*dy, mass=dx*dx+dy*dy;
    count.set(label,(count.get(label)||0)+1);slopes.add(s);
    const before=groups.get(f);
    if(!before||before.mass<mass)groups.set(f,{mass,label});
    if(before&&before.mass===mass)check(before.label===label,"maximal ties recover absolute components");
    edges.push([i,j,dx*dy>=0,label,f,mass]);
  }
  const rare=new Set([...count.keys()].filter(d=>count.get(d)<=n));
  const extremes=new Set([...groups.values()].map(z=>z.label));
  check(extremes.size===groups.size && [...extremes].every(x=>rare.has(x)),"inject rare length per folded slope");
  const neighbors=new Set(),degrees=new Map();
  for(const [i,j,flag,label,f,mass] of edges) {
    if(mass!==groups.get(f).mass)continue;
    C.maximalEdges++;
    for(const x of [i,j]) {
      const k=label+";"+x,tag=k+";"+flag;
      check(!neighbors.has(tag),"neighbor injectivity up to the slope sign");
      neighbors.add(tag);C.sameSignInjections++;
      degrees.set(k,(degrees.get(k)||0)+1);
    }
  }
  for(const v of degrees.values()){check(v<=2,"degree at a maximum");C.maximalDegreeTwoChecks++;}
  check(slopes.size<=2*groups.size,"ordinary/folded direction count");
  if(slopes.size>1) {
    check(n<=(slopes.size-1)**2 && n<=(2*rare.size-1)**2,"elementary direction incidence");
    C.noncollinearAlternatives++;
  } else {
    check(n<=2*rare.size+1 && rare.size===count.size,"single-line bound");
    C.collinearAlternatives++;
  }
  C.configurations++; C.unorderedPairs+=edges.length; C.directionClasses+=groups.size;
  C.largestSet=Math.max(n,C.largestSet);
  if(name)C.examples.push({name,sites:n,ordinary:slopes.size,folded:groups.size,rare:rare.size});
}
const grid=Array.from({length:16},(_,i)=>[i%4,Math.floor(i/4)]);
for(let mask=0;mask<65536;mask++)analyze(grid.filter((p,i)=>mask&(1<<i)));
for(const [u,v,r,s] of [[1,1,1,-1],[3,-2,1,4],[-5,1,2,-7],[8951,-594,3457,1681]])
  for(const n of [5,9,15]) {
    const points=[];
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)points.push([u*i+v*j,r*i+s*j]);
    analyze(points,"transformed grid "+[u,v,r,s].join(",")+" / "+n);
  }
analyze([[0,0],[1,-1],[1,1],[2,0],[3,-1],[3,1],[4,0]],"seven-site sharpening control");
console.log(JSON.stringify(C,null,2));
