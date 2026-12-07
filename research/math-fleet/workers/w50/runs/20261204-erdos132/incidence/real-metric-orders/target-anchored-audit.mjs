// Independent of the diameter-anchored search. Fix an occurrence of the colour being counted.
function enumerate(palette, target) {
  const m=target, pts=[[0,0],[2*m,0]];
  for (const x of palette) for (const y of palette) {
    const u=x-y+m, v=4*m*x-u*u;
    if (v>=0) {pts.push([u,v]); if(v>0) pts.push([u,-v]);}
  }
  function distance(i,j) {
    const [u,R]=pts[i], [v,S]=pts[j], product=Math.abs(R*S);
    let root=0; while ((root+1)*(root+1)<=product) ++root;
    if (root*root!==product) return -1;
    const numerator=(u-v)**2+Math.abs(R)+Math.abs(S)-2*Math.sign(R*S)*root;
    return numerator%(4*m) ? -1 : numerator/(4*m);
  }
  const D=pts.map((_,i)=>pts.map((_,j)=>distance(i,j)));
  const allowed=new Set(palette), internal=x=>x===3||x===9;
  const bySize={},maxBySize={},witness={};
  function extend(ids,cls,start,marked) {
    const s=ids.length;
    bySize[s]=(bySize[s]||0)+1;
    if(maxBySize[s]===undefined||maxBySize[s]<marked){maxBySize[s]=marked;witness[s]=ids.slice();}
    if(marked>s)throw Error('counterexample '+JSON.stringify({pts,ids,cls,s,marked}));
    for(let j=start;j<pts.length;++j) {
      const ds=ids.map(i=>D[i][j]);
      if(!ds.every(d=>allowed.has(d))) continue;
      const first=ds.findIndex(internal);
      const c=first<0?1+Math.max(...cls):cls[first];
      if(c>=3||cls.filter(x=>x===c).length>=4)continue;
      if(ds.some((d,l)=>internal(d)!==(cls[l]===c)))continue;
      extend([...ids,j],[...cls,c],j+1,marked+ds.filter(d=>d===target).length);
    }
  }
  extend([0,1],[0,1],2,1);
  return {palette,target,possibleObservers:pts.length-2,targetAnchoredSubsets:Object.values(bySize).reduce((a,b)=>a+b),bySize,maxBySize,witness};
}
const rows=[[[1,3,4,9],4],[[1,3,7,9],7],[[1,3,4,7,9],4]].map(([p,t])=>enumerate(p,t));
console.log(JSON.stringify(rows,null,2));
