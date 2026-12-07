// A positive oblong layout remains positive when a single rectangle is
// subdivided by a certified tiling of its exact shape, or when existing
// pieces already cover one consecutive-sided rectangular subboard exactly.
export function transportPhysicalSquares(seeds,rules,side,maxParent,accept,maxStates=20000){
 const by=new Map(),masks=new Map(),todo=[],newRows=[];
 const bit=k=>1n<<BigInt(k-1),maskOf=T=>T.reduce((z,q)=>z|bit(q[0]),0n);
 for(const [k,hex,tiles] of rules){if(k>maxParent)continue;const r={k,m:BigInt("0x"+hex),tiles};if(!by.has(k))by.set(k,[]);by.get(k).push(r);}
 for(const z of seeds){if(!masks.has(z.mask)){masks.set(z.mask,z);todo.push(z);}}
 function add(mask,tiles,parent,k,mode){
  const hex=mask.toString(16);if(masks.has(hex)||!accept(mask))return;
  if(maskOf(tiles)!==mask||tiles.length!==new Set(tiles.map(t=>t[0])).size)throw Error("Incorrect lifted inventory");
  const grid=new Uint8Array(side*side);
  for(const [j,x,y,w,h] of tiles){if(j<1||x<0||y<0||x+w>side||y+h>side||Math.min(w,h)!==j||Math.max(w,h)!==j+1)throw Error("Bad transformed oblong");
    for(let a=x;a<x+w;a++)for(let b=y;b<y+h;b++)if(grid[b*side+a]++)throw Error("Overlap");}
  if(grid.some(c=>c!==1))throw Error("Incomplete transformed square");
  const z={mask:hex,tiles,base:parent.mask,label:k,move:mode};masks.set(hex,z);todo.push(z);newRows.push(z);
 }
 let visits=0;
 for(;visits<todo.length&&visits<maxStates;visits++){
  const z=todo[visits],m=BigInt("0x"+z.mask),T=z.tiles,byLabel=new Map(T.map(q=>[q[0],q]));
  for(const [k,options] of by){const old=byLabel.get(k);
   for(const d of options){if(old){
     const rest=m^bit(k),next=rest|d.m;if((rest&d.m)||masks.has(next.toString(16))||!accept(next))continue;
     const [,x,y,w]=old;
     const part=d.tiles.map(([j,a,b,c,e])=>w===k?[j,x+a,y+b,c,e]:[j,x+b,y+a,e,c]);add(next,T.filter(q=>q!==old).concat(part),z,k,"subdivide");
    }else if((d.m&m)===d.m){
     const next=(m^d.m)|bit(k);if(masks.has(next.toString(16))||!accept(next))continue;
     const included=T.filter(q=>d.m&bit(q[0])),x=Math.min(...included.map(q=>q[1])),y=Math.min(...included.map(q=>q[2])),w=Math.max(...included.map(q=>q[1]+q[3]))-x,h=Math.max(...included.map(q=>q[2]+q[4]))-y;
     if(Math.min(w,h)!==k||Math.max(w,h)!==k+1)continue;
     add(next,T.filter(q=>!(d.m&bit(q[0]))).concat([[k,x,y,w,h]]),z,k,"compress");
    }
   }
  }
 }
 return {visited:visits,pending:todo.length-visits,initial:seeds.length,newRows};
}
