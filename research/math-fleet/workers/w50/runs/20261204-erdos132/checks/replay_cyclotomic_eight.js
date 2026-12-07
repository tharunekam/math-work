const replay = function(){
 const add=(a,b)=>a.map((x,i)=>x+b[i]), sub=(a,b)=>a.map((x,i)=>x-b[i]), eq=(a,b)=>a.every((x,i)=>x===b[i]), nz=a=>a.some(x=>x!==0);
 const mul=(a,b)=>{const c=[0,0,0,0];for(let i=0;i<4;i++)for(let j=0;j<4;j++){const k=i+j;c[k%4]+=a[i]*b[j]*(k<4?1:-1)}return c};
 const cj=a=>[a[0],-a[3],-a[2],-a[1]], residue=a=>((a.reduce((x,y)=>x+y,0)%2)+2)%2;
 const pi=[1,-1,0,0], unit=[0,0,0,1], one=[1,0,0,0];
 let divisions=0,normChecks=0,residueChecks=0,configurations=0,maxGrade=0,rareChecks=0,minimumRare=Infinity;
 const assert=(c,m)=>{if(!c)throw Error(m)};
 const div=a=>{const w0=(a[0]-a[1]-a[2]-a[3])/2;const w=[w0,w0+a[1],w0+a[1]+a[2],w0+a[1]+a[2]+a[3]];assert(w.every(Number.isSafeInteger)&&eq(mul(pi,w),a),"division");divisions++;return w};
 const grade=a=>{assert(nz(a),"zero grade");let k=0;while(!residue(a)){a=div(a);if(++k>100)throw Error("not separated")}maxGrade=Math.max(maxGrade,k);return k};
 assert(eq(cj(pi),mul(pi,unit)),"conjugation of uniformizer");assert(eq(mul(unit,[0,-1,0,0]),one),"unit inverse");
 const ramification={two:grade([2,0,0,0]),sqrt2:grade([0,1,0,-1])};
 assert(ramification.two===4&&ramification.sqrt2===2,"ramification");
 const points=[];for(let a=-1;a<=1;a++)for(let b=-1;b<=1;b++)for(let c=-1;c<=1;c++)for(let d=-1;d<=1;d++)points.push([a,b,c,d]);
 for(const a of points){assert(residue(cj(a))===residue(a),"residue conjugation");residueChecks++}
 const edge=points.map(()=>Array(points.length));
 for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++){const z=sub(points[i],points[j]),n=mul(z,cj(z)),k=grade(z);assert(nz(n)&&eq(cj(n),n)&&grade(n)===2*k,"norm grade");normChecks++;edge[i][j]=edge[j][i]={label:n.join(","),k}}
 function check(indices){const counts=new Map;for(let i=0;i<indices.length;i++)for(let j=i+1;j<indices.length;j++){const {label,k}=edge[indices[i]][indices[j]],a=counts.get(label);if(a){assert(a.k===k,"norm profile");a.count++}else counts.set(label,{k,count:1})}const R=[...counts.values()].filter(a=>a.count<=indices.length).length;assert(BigInt(indices.length)<=2n**BigInt(R),"rare bound");configurations++;rareChecks+=counts.size;minimumRare=Math.min(minimumRare,R)}
 const seedpoints=points.map((a,i)=>a.every(x=>x>=0)?i:-1).filter(i=>i>=0);
 for(let a=0;a<16;a++)for(let b=a+1;b<16;b++)for(let c=b+1;c<16;c++)for(let d=c+1;d<16;d++)for(let e=d+1;e<16;e++)check([a,b,c,d,e].map(i=>seedpoints[i]));
 let seed=0x8badf00d;const random=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 for(let t=0;t<5000;t++){const n=5+random(14),indices=new Set;while(indices.size<n)indices.add(random(points.length));check([...indices])}
 return {ring:"Z[t]/(t^4+1)",embedding:"t=exp(pi*i/4)",ramification,sites:points.length,divisions,normChecks,residueChecks,configurations,rareChecks,minimumRare,maxGrade,failures:0}
};
console.log(JSON.stringify(replay(),null,2));
