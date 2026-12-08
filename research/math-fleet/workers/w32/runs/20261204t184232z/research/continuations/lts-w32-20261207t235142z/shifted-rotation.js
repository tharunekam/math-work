const fs=require('fs');
function shiftedStudy(data){
  const out=[];
  const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a};
  const parse=s=>s.split(",").map(BigInt);
  for(const c of data.configs){
    const [v,u]=parse(c.w),q=v*v+u*u,aa=c.a.map(parse),bb=c.b.map(parse),n=aa.length;
    for(const [s,t,rx,ry] of [[1n,1n,2n,1n],[2n,3n,0n,0n],[2n,3n,7n,-11n]]){
      const A=aa.map(([x,y])=>[rx+s*(v*x+u*y),ry+s*(v*y-u*x)]);
      const B=bb.map(([x,y])=>[t*(v*x-u*y),t*(v*y+u*x)]);
      const as=new Set(A.map(p=>p.join(","))); if(as.size!==n||new Set(B.map(p=>p.join(","))).size!==n||B.some(p=>as.has(p.join(","))))throw Error("not disjoint");
      const labels=new Set();let g=0n,E=0n;const collisionCount=new Map();
      for(let i=0;i<n;i++){
        const [ax,ay]=aa[i],bins=new Map();
        for(let j=0;j<n;j++){
          const [bx,by]=bb[j],dx=A[i][0]-B[j][0],dy=A[i][1]-B[j][1],label=dx*dx+dy*dy;
          const cross=(v*v-u*u)*(ax*bx+ay*by)+2n*v*u*(ay*bx-ax*by);
          const expected=rx*rx+ry*ry+q*(s*s*(ax*ax+ay*ay)+t*t*(bx*bx+by*by))-2n*s*t*cross+
            2n*rx*(s*(v*ax+u*ay)-t*(v*bx-u*by))+2n*ry*(s*(v*ay-u*ax)-t*(v*by+u*bx));
          if(label!==expected||label<=0n)throw Error("formula");
          const key=label.toString();labels.add(key);g=gcd(g,label);
          for(const k of bins.get(key)||[]){const pair=k+","+j;collisionCount.set(pair,(collisionCount.get(pair)||0)+1)}
          if(!bins.has(key))bins.set(key,[]);bins.get(key).push(j);
        }
        for(const v of bins.values())E+=BigInt(v.length)**2n;
      }
      let max=0;for(const v of collisionCount.values())if(v>max)max=v;
      if(max>1||BigInt(labels.size)*E<BigInt(n)**3n||BigInt(labels.size)*(2n*BigInt(n)-1n)<BigInt(n)**2n)throw Error("energy");
      out.push({k:c.k,n,unit:c.unit,scales:[s.toString(),t.toString()],shift:[rx.toString(),ry.toString()],palette:labels.size,rawGcd:g.toString(),pinnedEnergy:E.toString(),maxSharedCollisionPins:max});
    }
  }
  return {cases:out,summary:{cases:out.length,mixedPairs:out.reduce((s,c)=>s+c.n*c.n,0),maxSharedCollisionPins:Math.max(...out.map(c=>c.maxSharedCollisionPins)),paletteRangeByN:[3,9,27,81,243].map(n=>({n,min:Math.min(...out.filter(c=>c.n===n).map(c=>c.palette)),max:Math.max(...out.filter(c=>c.n===n).map(c=>c.palette))}))}}
}
console.log(JSON.stringify(shiftedStudy(JSON.parse(fs.readFileSync(process.argv[2]||'correlated-rotation.json','utf8'))),null,2));
