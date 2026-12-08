// Exact residue graph on F25 = F5[j]/(j^2+2).
const q=5, mod=x=>(x%q+q)%q, val=(x,y)=>mod(x)+q*mod(y);
const norm=(i,j)=>mod((i%5-j%5)**2+2*(Math.floor(i/5)-Math.floor(j/5))**2);
const vertices=Array.from({length:25},(_,i)=>i);
const bit=i=>2**i, all=bit(25)-1;
const norms=vertices.map(i=>vertices.map(j=>norm(i,j)));
function maximumClique(mask){
  const adj=vertices.map(i=>vertices.reduce((a,j)=>a+(i!==j&&(mask&bit(norms[i][j]-1))?bit(j):0),0));
  let best=[],count=0;
  function visit(used,candidates){
    if(used.length>best.length){best=used.slice();count=0;}
    if(used.length===best.length)count++;
    while(candidates){
      if(used.length+pop(candidates)<best.length)break;
      const b=candidates&-candidates,x=31-Math.clz32(b);candidates^=b;
      visit(used.concat(x),candidates&adj[x]);
    }
  }
  visit([0],adj[0]);
  return {size:best.length,sets_through_zero:count,example:best};
}
function pop(v){v-= (v>>>1)&0x55555555;v=(v&0x33333333)+((v>>>2)&0x33333333);return ((v+(v>>>4)&0x0f0f0f0f)*0x01010101)>>>24;}
function triangleFreeMask(h){
  const pairs=vertices.map(z=>[]);
  for(let a=0;a<25;a++)for(let b=a+1;b<25;b++)for(let c=b+1;c<25;c++)
    if(norms[a][b]===h&&norms[a][c]===h&&norms[b][c]===h)
      for(const [x,y,z] of [[a,b,c],[b,a,c],[c,a,b]])pairs[x].push([bit(y),bit(z)]);
  let best=[],count=0;
  function visit(chosen,used,candidates){
    if(chosen.length>best.length){best=chosen.slice();count=0;}
    if(chosen.length===best.length)count++;
    while(candidates){
      if(chosen.length+pop(candidates)<best.length)break;
      const b=candidates&-candidates,x=31-Math.clz32(b);candidates^=b;
      let next=candidates;
      for(const [r,s] of pairs[x]){if(used&r)next&=~s;if(used&s)next&=~r;}
      visit(chosen.concat(x),used|b,next);
    }
  }
  visit([0],1,all^1);
  return {size:best.length,sets_through_zero:count,example:best,triangles:pairs.reduce((t,r)=>t+r.length,0)/3};
}
const masks=Array.from({length:15},(_,i)=>({mask:i+1,...maximumClique(i+1)}));
for(const r of masks)for(const x of r.example)for(const y of r.example)if(x!==y && !(r.mask&bit(norms[x][y]-1)))throw Error("invalid norm-clique witness");
const triangle_free=Array.from({length:4},(_,i)=>({norm:i+1,...triangleFreeMask(i+1)}));
for(const r of triangle_free)for(const x of r.example)for(const y of r.example)for(const z of r.example)if(x<y&&y<z&&norms[x][y]===r.norm&&norms[x][z]===r.norm&&norms[y][z]===r.norm)throw Error("invalid triangle-free witness");
const output={field:"F5[j]/(j^2+2)",masks,triangle_free};
console.log(JSON.stringify(output,null,2));
