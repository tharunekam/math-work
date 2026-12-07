export function nearWindmills(seed, options={}) {
  const k0=Math.min(...seed.map(r=>r[0])),other=seed.filter(r=>r[0]!==k0),side=options.side??376,H=options.height??side,range=options.range??14,keep=options.keep??60;
  let out=[],tested=0,unique=new Set();
  const overlap=(a,b)=>Math.max(0,Math.min(a[1]+a[3],b[1]+b[3])-Math.max(a[1],b[1]))*Math.max(0,Math.min(a[2]+a[4],b[2]+b[4])-Math.max(a[2],b[2]));
  for(let rot=0;rot<2;rot++)for(let chir=0;chir<2;chir++){
    const cw=k0+rot,ch=k0+1-rot,roles=[[],[],[],[]],centers=new Set();
    for(let i=0;i<other.length;i++)for(let rr=0;rr<2;rr++){
      const a=other[i],w=a[0]+rr,h=a[0]+1-rr;
      let offsets=[[0,-h],[cw,0],[cw-w,ch],[-w,ch-h]];
      if(chir)offsets=offsets.map(([x,y])=>[cw-x-w,y]);
      for(let r=0;r<4;r++){const [dx,dy]=offsets[r],x=a[1]-dx,y=a[2]-dy;roles[r].push({i,k:a[0],x,y,dx,dy,w,h});}
    }
    for(const a of roles[0])for(const b of roles[1])if(a.i!==b.i&&Math.max(Math.abs(a.x-b.x),Math.abs(a.y-b.y))<=range*2){
      for(const x of [a.x,b.x,Math.round((a.x+b.x)/2)])for(const y of [a.y,b.y,Math.round((a.y+b.y)/2)])centers.add(x+','+y);
    }
    const oldcost=other.map(a=>a[3]*a[4]-overlap(a,[0,0,0,side,H]));
    for(const key of centers){
      let [x,y]=key.split(',').map(Number);if(x<0||y<0||x+cw>side||y+ch>H)continue;
      const nearest=roles.map(list=>list.filter(u=>Math.max(Math.abs(u.x-x),Math.abs(u.y-y))<=range).sort((a,b)=>Math.abs(a.x-x)+Math.abs(a.y-y)-Math.abs(b.x-x)-Math.abs(b.y-y)).slice(0,5));
      if(nearest.some(l=>l.length===0))continue;
      for(const a of nearest[0])for(const b of nearest[1])for(const c of nearest[2])for(const d of nearest[3]){
        const arms=[a,b,c,d],used=new Set(arms.map(t=>t.i));if(used.size!==4)continue;
        const tile=[k0,x,y,cw,ch],poses=arms.map(t=>[t.k,x+t.dx,y+t.dy,t.w,t.h]);
        let token=[...tile,...poses.flat()].join(',');if(unique.has(token))continue;unique.add(token);tested++;
        let moved=[tile,...poses],cost=0;
        for(const u of moved){
          cost+=u[3]*u[4]-overlap(u,[0,0,0,side,H]);
          for(let i=0;i<other.length;i++)if(!used.has(i))cost+=overlap(u,other[i]);
        }
        for(let i=0;i<other.length;i++)if(!used.has(i))cost+=oldcost[i];
        if(out.length>=keep&&cost>=out.at(-1).cost)continue;
        const board=other.filter((_,i)=>!used.has(i)).concat(moved),id=arms.map(t=>t.k).join(',')+'/'+rot+'/'+chir;
        out.push({cost,id,board,center:tile,arms:poses});out.sort((a,b)=>a.cost-b.cost);if(out.length>keep)out.pop();
      }
    }
  }
  return {tested,out};
}
