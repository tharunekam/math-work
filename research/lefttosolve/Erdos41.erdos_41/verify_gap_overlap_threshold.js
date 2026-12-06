// Exact BigInt regression checks for GapOverlapThreshold.md.
function verify(){
 const assert=(p,msg)=>{if(!p)throw Error(msg)};
 const pairs=a=>a.flatMap((x,i)=>a.slice(i+1).map(y=>[x,y]));
 const abs=x=>x<0n?-x:x;
 const gaps=a=>new Set(pairs(a).map(([x,y])=>abs(x-y)));
 function b3(a){const s=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){let x=a[i]+a[j]+a[k];if(s.has(x))return false;s.add(x)}return true;}
 function graph(F,A){const D=gaps(A);return F.map((x,i)=>F.map((y,j)=>i!==j&&D.has(abs(x-y))));}
 function check(F,A){const g=graph(F,A),n=F.length;let M=0,E=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E+=+g[i][j];let cliques=0,outside=0,edgechecks=0;
  for(let m=1;m<(1<<n);m++){const v=Array.from({length:n},(_,i)=>i).filter(i=>m&(1<<i));if(!pairs(v).every(([i,j])=>g[i][j]))continue;M=Math.max(M,v.length);cliques++;if(v.length>=3)for(let i=0;i<n;i++)if(!(m&(1<<i))){const z=v.filter(j=>g[i][j]).length;if(z>2)assert(v.every(j=>g[i][j]),"nonextending clique neighbor");outside++;}}
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(g[i][j]){let common=g[i].filter((v,k)=>v&&g[j][k]).length;assert(common<=2*(M-2),"common neighbor bound");edgechecks++}
  let t=Math.ceil(Math.sqrt(n))+2,active=Array.from({length:n},(_,i)=>i),sizes=[],cross=0;
  while(true){let best=[];for(let m=1;m<(1<<active.length);m++){let v=active.filter((_,i)=>m&(1<<i));if(v.length>best.length&&pairs(v).every(([i,j])=>g[i][j]))best=v;}if(best.length<t)break;let rem=active.filter(i=>!best.includes(i));for(const i of rem){let d=best.filter(j=>g[i][j]).length;assert(d<=2,"outside maximal clique");cross+=d;}sizes.push(best.length);active=rem;}
  const r=active.length,internal=pairs(active).filter(([i,j])=>g[i][j]).length;
  assert(4*internal<=r*(r+2*(t-2)),"residual edge bound");
  assert(E<=sizes.reduce((s,m)=>s+m*m/2,0)+r*r/4+2*n*n/t+n*t/2+1e-9,"partition bound");
  assert(E<=Math.max(n*n/4,M*n/2)+4*n**1.5,"global bound");
  if(M>=n/2&&M>=3)assert(E<=n*n/4+(M-n/2)**2+2*n,"majority bound");
  return [cliques,outside,edgechecks];
 }
 let count=0,tot=[0,0,0],sharp=0;
 function record(F,A){assert(b3(F)&&b3(A),"not B3");let v=check(F,A);tot=tot.map((x,i)=>x+v[i]);count++;}
 const rows=[];for(let a=1;a<15;a++)for(let b=a+1;b<25;b++)for(let c=b+1;c<32;c++){const f=[0n,BigInt(a),BigInt(b),BigInt(c)];if(b3(f))rows.push(f);}
 for(let i=0;i<rows.length;i+=3){record(rows[i],rows[(i*173+11)%rows.length]);}
 for(let n=4;n<=9;n++){const F=Array.from({length:n},(_,i)=>4n**BigInt(i)-1n);for(let k=2;k<=n-2;k++){const edgeblocks=[];for(let i=0;i<k;i++)for(let j=k;j<n;j++)edgeblocks.push([F[i],F[j]]);const B=4n*F[n-1]+1n;const lift=blocks=>blocks.flatMap((block,i)=>block.map(x=>B*8n**BigInt(i)+x));for(let type=0;type<2;type++){const A=lift(type===0?edgeblocks:[F.slice(0,k),F.slice(k)]);const G=graph(F,A);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)assert(G[i][j]===((i<k)!==(j<k) ? type===0:type===1),"sharp graph");record(F,A);sharp++;}}}
 return {graphs:count,cliques:tot[0],outside_checks:tot[1],edge_checks:tot[2],sharp_examples:sharp};
}
console.log(verify());
