/** Recover exact, non-overlapping boundary chains close to an integral seed.
 * Boundary order is taken from the seed separately on each of the four sides.
 * The result contains explicit placements covering every boundary unit. */
function outerPerimeters(seed,side,near,cornerChoices=2,chainCap=6,keepCap=32,minimumCornerLabel=0,maxValid=Infinity,{edgeFilter=null,frameFilter=null,maxCombined=Infinity}={}) {
  const labels=seed.map(x=>x[0]),index=new Map(labels.map((k,i)=>[k,i]));
  const bits=labels.map((_,i)=>1n<<BigInt(i)),corners=[];
  const boxArea=(a,b)=>Math.max(0,Math.min(a[1]+a[3],b[1]+b[3])-Math.max(a[1],b[1]))*
    Math.max(0,Math.min(a[2]+a[4],b[2]+b[4])-Math.max(a[2],b[2]));
  function dist(p,t){return Math.abs(p[1]-t[1])+Math.abs(p[2]-t[2])+(p[3]!==t[3]?1:0);}
  for(let c=0;c<4;c++){
    const opts=[];
    for(const p of seed){const k=p[0];if(k<minimumCornerLabel)continue;
      for(const w of [k,k+1]){
        const h=2*k+1-w,t=[k,c&1?side-w:0,c&2?side-h:0,w,h];
        opts.push({k,t,score:dist(p,t)});
      }
    }
    const selected=new Set(opts.sort((a,b)=>a.score-b.score).map(x=>x.k).filter((k,i,a)=>a.indexOf(k)===i).slice(0,cornerChoices));
    corners.push(opts.filter(o=>selected.has(o.k)));
  }
  const kept=[],stats={cornerTuples:0,chainCalls:0,chainHits:0,combined:0,valid:0,edgeRejected:0,frameRejected:0};
  const cache=new Map(),keys=new Set();
  function chains(edge,a,b) {
    const key=[edge,a[0],a[3],b[0],b[3]].join('/');if(cache.has(key)){stats.chainHits++;return cache.get(key);}
    stats.chainCalls++;
    const axis=edge<2?1:2,first=a[axis+2],stop=side-b[axis+2],high=edge%2;
    const eligible=seed.filter(p=>{
      const z=axis===1?2:1,off=high?side-p[z]-p[z+2]:p[z];
      return p[0]!==a[0]&&p[0]!==b[0]&&off<=near;
    }).sort((u,v)=>(2*u[axis]+u[axis+2])-(2*v[axis]+v[axis+2]));
    const dp=Array.from({length:stop+1},()=>[]);if(first>stop)return [];
    dp[first]=[{mask:0n,tiles:[],cost:0}];
    for(const p of eligible){
      const k=p[0],bit=bits[index.get(k)];
      for(let pos=stop-1;pos>=first;pos--){
        if(!dp[pos].length)continue;
        for(const w of [k,k+1]){
          const h=2*k+1-w,len=axis===1?w:h;if(pos+len>stop)continue;
          const t=axis===1?[k,pos,high?side-h:0,w,h]:[k,high?side-w:0,pos,w,h];
          if(Math.abs(t[axis]-p[axis])>near)continue;
          const out=dp[pos+len],cost=dist(p,t);
          for(const u of dp[pos]){
            const tiled=[...u.tiles,t];
            if(pos+len===stop&&edgeFilter&&!edgeFilter(edge,[a,...tiled,b])){stats.edgeRejected++;continue;}
            out.push({mask:u.mask|bit,tiles:tiled,cost:u.cost+cost});
          }
          if(out.length>chainCap)out.sort((a,b)=>a.cost-b.cost).splice(chainCap);
        }
      }
    }
    cache.set(key,dp[stop]);return dp[stop];
  }
  function combine(c){
    stats.cornerTuples++;const ct=c.map(x=>x.t),base=ct.reduce((m,t)=>m|bits[index.get(t[0])],0n);
    const edges=[[0,1],[2,3],[0,2],[1,3]].map(([a,b],i)=>chains(i,ct[a],ct[b]).filter(x=>!(x.mask&base)));
    if(edges.some(x=>!x.length))return;
    edges.sort((a,b)=>a.length-b.length);
    function go(i,mask,tiles,cost){
      if(stats.valid>=maxValid||stats.combined>=maxCombined)return;
      if(i<4){
        for(const e of edges[i])if(!(e.mask&mask)&&!tiles.some(p=>e.tiles.some(q=>boxArea(p,q))))go(i+1,mask|e.mask,[...tiles,...e.tiles],cost+e.cost);
        return;
      }
      stats.combined++;
      for(let j=0;j<tiles.length;j++)for(let k=0;k<j;k++)if(boxArea(tiles[k],tiles[j]))return;
      if(frameFilter&&!frameFilter(tiles)){stats.frameRejected++;return;}
      stats.valid++;const frame=tiles.slice().sort((a,b)=>a[0]-b[0]),key=JSON.stringify(frame);
      if(keys.has(key))return;
      const all=[...frame,...seed.filter(t=>!(mask&bits[index.get(t[0])] ))];
      let overlap=0;for(let j=0;j<all.length;j++)for(let k=0;k<j;k++)overlap+=boxArea(all[j],all[k]);
      if(kept.length===keepCap&&overlap>kept.at(-1).overlap)return;
      kept.push({overlap,cost,frame,tiles:all});
      kept.sort((a,b)=>a.overlap-b.overlap||a.cost-b.cost);keys.add(key);
      if(kept.length>keepCap){const old=kept.pop();keys.delete(JSON.stringify(old.frame));}
    }
    go(0,base,ct,c.reduce((n,x)=>n+x.score,0));
  }
  function assign(i,c,mask){if(stats.valid>=maxValid||stats.combined>=maxCombined)return;if(i===4){combine(c);return;}
    for(const o of corners[i]){const b=bits[index.get(o.k)];if(!(mask&b))assign(i+1,[...c,o],mask|b);}
  }
  assign(0,[],0n);
  return {side,near,cornerChoices,chainCap,minimumCornerLabel,maxValid:Number.isFinite(maxValid)?maxValid:null,stats,kept};
}
export {outerPerimeters};
