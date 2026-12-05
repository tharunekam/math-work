function children(y) {
  const m=y.length;
  function step(s,i){return ((y[i]^((s>>1)|(s&1)))<<1)|(s>>1)}
  const b=[0,1,2,3];
  for(let i=m-1;i>=0;i--) for(let a=0;a<4;a++) b[a]=step(b[a],i);
  const seen=new Set(),ws=[];
  for(let a=0;a<4;a++){
    const orbit=[], map=[-1,-1,-1,-1]; let s=a;
    while(map[s]<0){map[s]=orbit.length;orbit.push(s);s=b[s];}
    const cyc=orbit.slice(map[s]);const tag=Math.min(...cyc);
    if(seen.has(tag))continue;seen.add(tag);
    const n=m*cyc.length,x=new Uint8Array(n);let c=tag;
    for(let j=n-1;j>=0;j--){x[j]=c>>1;c=step(c,j%m)}
    if(c!==tag)throw Error("cyclic state");
    for(let j=0;j<n;j++)if((x[(j+n-1)%n]^(x[j]|x[(j+1)%n]))!==y[j%m])throw Error("forward mismatch");
    ws.push(x);
  }return ws;
}

function study(depth){let level=[[Uint8Array.of(1),0]],events=[],dist=Infinity;for(let a=1;a<depth;a++){let next=[];for(let [y,previous] of level)for(const x of children(y)){let jump=x.length>y.length&&y.length>1;if(jump){events.push([a,y.length,previous||null]);if(previous)dist=Math.min(dist,a-previous);}next.push([x,jump?a:previous]);}level=next;}return {depth,dist,events};}

console.log(JSON.stringify(study(Number(process.argv[2]||20000)),null,2));
