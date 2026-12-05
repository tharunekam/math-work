// Independently index the physical points in each translated candidate vector plane.
// Each shared pair gives a direct equivalence between a membership variable and
// the signed third-point equation. If a label has several equations, every pair
// of endpoint truth values must agree. A star per label suffices.
export function directCosetFit(G,basis,pairs,labels) {
 const points=[],local=new Map();
 for(let code=0;code<27;code++){let q=code,p=0;for(const b of basis){for(let j=q%3;j>0;j--)p=G.add(p,b);q=Math.floor(q/3);}local.set(p,code);points.push(p);}
 if(local.size!==27)throw Error('degenerate vector plane');
 const hub=new Map(),edges=Array.from({length:351},()=>new Set());
 for(let a=0;a<G.localDirs.length;a++){
  const d=G.rep[points[G.localDirs[a]]];
  for(const [f,x,y]of pairs[d]){
   for(const shift of points){const z=G.add(x,shift);if(z===x||z===y)continue;
    const s=local.get(G.add(G.add(x,y),z));if(s===undefined)throw Error('coset equation leaves the host');
    const node=a*27+s,label=labels[f*2187+z];
    if(!hub.has(label))hub.set(label,node);
    else {const other=hub.get(label);if(node!==other){edges[node].add(other);edges[other].add(node);}}
   }
  }
 }
 const flat=edges.map(e=>Array.from(e));
 return T=>{
  for(let a=0;a<13;a++)for(const neighbor of flat[27*a+T[a]])if(T[Math.floor(neighbor/27)]!==neighbor%27)return false;
  return true;
 };
}
