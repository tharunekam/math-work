/** Recover every physical rectangle with integer arithmetic, then check each unit cell exactly once. */
export function independentlyPlace(graph, inv, delta, record) {
 const [K,mask,l,r,sign]=record,n=graph.regions.length,half=n>>1,D=BigInt(inv.den);
 const rhs=Array.from({length:n},(_,i)=>i<half?2*((l>>i)&1)-1:2*((r>>(i-half))&1)-1).concat(delta);
 const xs=inv.num.map(row=>{const v=row.reduce((s,a,i)=>s+BigInt(a)*BigInt(rhs[i]),0n);
  if(v%D)throw Error('Non-integral contact');return sign*Number(v/D);});
 const at=i=>i<0?0:xs[i],W=at(graph.endx),H=at(graph.endy);
 if(Math.min(W,H)!==K||Math.abs(W-H)!==Math.abs(delta))throw Error('Target shape');
 const cells=new Uint8Array(W*H),tiles=[],ids=new Set();let actual=0n;
 for(const [a,b,c,d] of graph.regions){const x=at(a),y=at(c),w=at(b)-x,h=at(d)-y,k=Math.min(w,h);
 if(k<1||Math.max(w,h)!==k+1||ids.has(k)||x<0||y<0||x+w>W||y+h>H)throw Error('Shape');
 ids.add(k);actual|=1n<<BigInt(k-1);tiles.push([k,x,y,w,h]);
 for(let yy=y;yy<y+h;yy++)for(let xx=x;xx<x+w;xx++)if(cells[yy*W+xx]++)throw Error('Overlap');}
 if(actual.toString(16)!==mask||cells.some(c=>c!==1))throw Error('Coverage');
 return [W,H,tiles.sort((a,b)=>a[0]-b[0])];
}
