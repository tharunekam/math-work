// Integer Cartesian placements and exact rational circumradii for every triple.
const sq=(a,b)=>BigInt(a[0]-b[0])**2n+BigInt(a[1]-b[1])**2n;
const put=(M,k)=>M.set(k,(M.get(k)||0)+1);
function geometry(S){
  let diam=0n,high=[0n,1n],triples=0;
  for(let i=0;i<S.length;i++)for(let j=0;j<i;j++){
    const d=sq(S[i],S[j]);if(d>diam)diam=d;
    for(let k=0;k<j;k++){
      const a=S[i],b=S[j],c=S[k];
      const det=BigInt((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]));
      if(!det)continue;
      const num=d*sq(b,c)*sq(a,c),den=4n*det*det;
      if(num*high[1]>high[0]*den)high=[num,den];triples++;
    }
  }
  if(diam*high[1]>high[0])high=[diam,1n];
  return {diam,high,triples};
}
function rigid(B,rot,t){
  return B.map(([i,j])=>{const x=rot===0?i:rot===1?-j:rot===2?-i:j;
    const y=rot===0?j:rot===1?i:rot===2?-j:-i;return [x+t[0],y+t[1]]});
}
function grade(A,B,ga,gb){
  const dists=A.map(a=>B.map(b=>sq(a,b)));
  const low=dists.flat().reduce((a,b)=>a<b?a:b);
  if(low*ga.high[1]<=ga.high[0]||low*gb.high[1]<=gb.high[0])return false;
  const cross=new Map(),all=new Map();
  const sites=A.concat(B);
  for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++)put(all,sq(sites[i],sites[j]));
  for(const row of dists)for(const d of row)put(cross,d);
  const cap=(a)=>{const f=new Map();for(const d of a)put(f,d);return Math.max(...f.values())};
  if(dists.some(row=>cap(row)>2)||B.some((_,j)=>cap(dists.map(row=>row[j]))>2))throw Error("test circle has three points");
  for(const [d,n] of cross)if(all.get(d)!==n||n>2*Math.min(A.length,B.length))throw Error("cross not rare");
  const R=[...all.values()].filter(w=>w<=sites.length).length;
  if(2*cross.size<Math.max(A.length,B.length)||4*R<sites.length||(sites.length>=5&&R<2))throw Error("cross count");
  return true;
}
function run(){
  const base=[[0,0],[2,0],[4,1],[4,-1],[-1,3],[1,-2]];
  const shapes=Array.from({length:63},(_,i)=>base.filter((_,j)=>(i+1>>j)&1));
  const info=shapes.map(geometry);
  let trials=0,separated=0,near=0,orientations=0;
  for(let i=0;i<shapes.length;i++)for(let j=0;j<shapes.length;j++)for(let rot=0;rot<4;rot++){
    orientations++;
    for(const t of [[0,0],[3,0],[6,2],[21,-7],[101,13]]){
      trials++;
      if(grade(shapes[i],rigid(shapes[j],rot,t),info[i],info[j]))separated++;else near++;
    }
  }
  const arc=[[63,16],[60,25],[56,33]],origin=[0,0],g=geometry(arc);
  const rad=sq(arc[0],origin);
  if(!arc.every(x=>sq(x,origin)===rad)||g.diam>=rad||g.high[0]!==rad*g.high[1])
    throw Error("circumradius necessity example");
  return {template_pairs:shapes.length**2,orientations,trials,separated,below_threshold:near,
    diameter_only_example:{arc,origin,common_cross_square:Number(rad),diameter_square:Number(g.diam),cross_fiber:3},
    failures:0};
}
console.log(JSON.stringify(run(),null,2));
