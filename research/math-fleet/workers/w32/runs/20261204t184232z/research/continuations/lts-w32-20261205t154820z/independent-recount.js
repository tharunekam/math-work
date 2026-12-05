function audit(rows){
 const N=p=>p[0]**2n+p[1]**2n;
 const gcdn=(x,y)=>y===0n?x:gcdn(y,x%y);
 const sortPt=(a,b)=>{for(let v of [N(a.z)-N(b.z),a.z[0]-b.z[0],a.z[1]-b.z[1],BigInt(a.tag-b.tag)])if(v!==0n)return v>0n?1:-1;return 0};
 function generator(p){for(let y=1;y<p;y++)for(let x=1;x<=y;x++)if(x*x+y*y===p)return [BigInt(x),BigInt(y)];throw Error("no generator")}
 function points(row,side){
  const pp=row.blocks.flat().map(BigInt);
  const groups=Array.from({length:16},(_,tag)=>{
   const omit=[Math.floor(tag/4),tag%4];let re=1n,im=0n;
   for(let j=0;j<8;j++){
    const k=j%4,b=Math.floor(j/4);if(k===omit[b])continue;
    let [x,y]=generator(Number(pp[j]));if(k===3&&(omit[b]+side)%2===0)y=-y;
    [re,im]=[re*x-im*y,im*x+re*y];
   }
   const a=[];for(let y=16;y>=-16;y--)for(let x=16;x>=-16;x--){
    let t=BigInt(x*x+y*y);if(t===0n||t%2n!==BigInt(side)||pp.some(p=>gcdn(t,p)!==1n))continue;
    a.push({tag,z:[re*BigInt(x)-im*BigInt(y),im*BigInt(x)+re*BigInt(y)]});
   }
   return a.sort(sortPt);
  });
  if(row.policy==="equal")return groups.flatMap(a=>a.slice(0,row.n/16));
  return groups.map(a=>a[0]).concat(groups.flatMap(a=>a.slice(1)).sort(sortPt).slice(0,row.n-16));
 }
 return rows.map(row=>{
  const A=points(row,0),B=points(row,1),ss=new Set(),vectors=new Map();let g=0n,min=null,max=0n;
  for(let a of A)for(let b of B){let x=a.z[0]-b.z[0],y=a.z[1]-b.z[1],t=(x+y)**2n-2n*x*y;ss.add(t);g=gcdn(t,g);if(min===null||min>t)min=t;if(max<t)max=t;let key=x+","+y;vectors.set(key,1+(vectors.get(key)||0))}
  let maxR=0;for(let v of vectors.values())if(v>maxR)maxR=v;
  let qa=Array(16).fill(0),qb=Array(16).fill(0);A.forEach(p=>qa[p.tag]++);B.forEach(p=>qb[p.tag]++);
  if(ss.size!==row.k||g.toString()!==row.gcd||min.toString()!==row.min||max.toString()!==row.max||vectors.size!==row.distinct_vectors||maxR!==row.max_vector_multiplicity||JSON.stringify(qa)!==JSON.stringify(row.quotas_A)||JSON.stringify(qb)!==JSON.stringify(row.quotas_B))throw Error("mismatch "+JSON.stringify(row));
  return {blocks:row.blocks,n:row.n,policy:row.policy,palette:ss.size,vector_cap:maxR,match:true}
 });
}
const rows=JSON.parse(require('fs').readFileSync(require('path').join(__dirname,'orientation-masks-results.json'),'utf8'));
console.log(JSON.stringify(audit(rows),null,2));
