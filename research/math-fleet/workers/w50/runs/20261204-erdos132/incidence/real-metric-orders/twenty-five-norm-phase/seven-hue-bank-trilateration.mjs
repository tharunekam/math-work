// Exact seven-hue trilateration in the squared metric 3x²+y².
// Distances are 3z²+Lz+C/4 for the seven pairs (L,C).
const hues=[[-9,31],[-3,19],[-3,3],[3,7],[9,43],[9,27],[3,39]];
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const mod5=x=>(x%5+5)%5;
const zero=p=>p.every(x=>x===0);
function possible(poly) {
  const p=[...poly];
  while(p.length&&p.at(-1)===0)p.pop();
  if(!p.length)return true;
  return p.at(-1)/p.reduce((g,k)=>gcd(g,k),0)%5===0;
}
function direction(x,y) {return (x<0||x===0&&y<0?[-x,-y]:[x,y]).join();}
function enumerate(triangle) {
  const rays=new Map(),exceptional=new Set();
  let assignments=0,identities=0;
  for(const [A,a] of hues)for(const [j,[B,b]] of hues.entries())
  for(const [C,c] of hues)for(const [D,d] of hues) {
    if(triangle&&j!==0)continue;
    assignments++;
    const P=triangle?[0]:[a+b-c-d-16,4*(A+B-C-D)];
    if(!possible(P))continue;
    const y0=3*(d-c),y1=12*(D-C);
    const x0=triangle?(96+2*y0-12*(a-c))/6:b-a;
    const x1=triangle?(2*y1-48*(A-C))/6:4*(B-A);
    if(![x0,x1,y0,y1].every(Number.isInteger))throw Error("nonintegral numerator");
    const Q=[3*x0*x0+y0*y0+3*48**2-6*48*x0-a*48**2/4,
      6*x0*x1+2*y0*y1-6*48*x1-A*48**2,3*x1*x1+y1*y1-3*48**2];
    if(!possible(Q))continue;
    if(!zero(P)||!zero(Q)) {
      if(!triangle||Q[2]!==0||Q[1]===0)throw Error("extra residual polynomial");
      let num=-Q[0],den=Q[1];
      const factor=gcd(num,den)*Math.sign(den);num/=factor;den/=factor;
      if(12*num*num-36*num*den+31*den*den<=48*den*den)throw Error("exception within diameter");
      exceptional.add([num,den].join("/"));continue;
    }
    identities++;
    const ray=[mod5(2*x1),mod5(2*y1)].join();
    if(!rays.has(ray))rays.set(ray,[]);
    rays.get(ray).push({x0,y0,x1,y1});
  }
  const short=new Set(),long=new Set(),data=[];
  for(const [ray,points] of rays) {
    if(new Set(points.map(p=>[p.x1,p.y1].join())).size!==1)throw Error("different leading slopes");
    const distance=(p,q)=>(3*(p.x0-q.x0)**2+(p.y0-q.y0)**2)/48**2;
    const localShort=new Set(),localLong=new Set();
    for(let i=0;i<points.length;i++)for(let j=0;j<i;j++) {
      const p=points[i],q=points[j],v=direction((p.x0-q.x0)/48,(p.y0-q.y0)/48),d=distance(p,q);
      if(d===4){short.add(v);localShort.add(v);}
      if(d===12){long.add(v);localLong.add(v);}
    }
    let largest=0,fours=0;
    for(let mask=1;mask<1<<points.length;mask++) {
      const subset=points.filter((_,i)=>mask&(1<<i));
      const edges=subset.flatMap((p,i)=>subset.slice(0,i).map(q=>distance(p,q)));
      if(edges.some(d=>d!==4&&d!==12))continue;
      largest=Math.max(largest,subset.length);
      if(subset.length===4){fours++;if(!triangle&&edges.filter(d=>d===4).length!==5)throw Error("four-site shape");}
    }
    data.push({ray,sites:points.length,largest,fours,short:[...localShort].sort(),long:[...localLong].sort()});
  }
  if([...short].sort().join(";")!=="0,2;1,-1;1,1"||[...long].sort().join(";")!==(triangle?"1,-3;1,3;2,0":"1,-3;1,3"))throw Error("new direction "+JSON.stringify([[...short],[...long]]));
  if(identities!==(triangle?39:30)||rays.size!==6)throw Error("wrong neighborhood");
  return {assignments,identities,exceptional:[...exceptional].sort(),rays:data};
}
console.log(JSON.stringify({rhombus:enumerate(false),triangle:enumerate(true)},null,2));
