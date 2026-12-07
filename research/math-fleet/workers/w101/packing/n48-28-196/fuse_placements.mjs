// A binary fusion chooses, independently per tile, between two proposed
// placements. Interacting rectangles form a sparse graph. Exact variable
// elimination optimizes total pairwise intersection area over all 2^n choices.
function intersection(a,b) {
  return Math.max(0,Math.min(a[1]+a[3],b[1]+b[3])-Math.max(a[1],b[1]))*
         Math.max(0,Math.min(a[2]+a[4],b[2]+b[4])-Math.max(a[2],b[2]));
}
export function fusePlacements(first,second,{widthLimit=17,preferSecond=false,weights,side,profileWeight=0}={}) {
  const n=first.length, unary=Array(n).fill(0), adj=Array.from({length:n},()=>new Set());
  if(second.length!==n||first.some((t,i)=>t[0]!==second[i][0]))throw Error("Tile IDs differ");
  const buckets=Array.from({length:n},()=>new Set()), stack=[];
  let constant=0,maxWidth=0;
  function add(ids,table) {
    const f={ids,table};
    for(const i of ids)buckets[i].add(f);
  }
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const w=weights?.[i*n+j]??1;
    const a=w*intersection(first[i],first[j]),b=w*intersection(second[i],first[j]);
    const c=w*intersection(first[i],second[j]),d=w*intersection(second[i],second[j]);
    constant+=a;unary[i]+=b-a;unary[j]+=c-a;
    const mixed=d-b-c+a;
    if(mixed){
      add([i,j],[0,0,0,mixed]);adj[i].add(j);adj[j].add(i);
    }
  }
  // Excess interval length on each row and column is a necessary lower bound
  // on overlap. For neighboring poses only a few tiles change each line. Add
  // the exact line energy as a small higher-order factor when it changes sign.
  let projectionCount=0;
  if(profileWeight){
    if(!Number.isSafeInteger(side)||side<1)throw Error("Invalid board side");
    for(const axis of [1,2]){
      const size=axis+2,cross=axis===1?4:3;
      for(let line=0;line<side;line++){
        let baseLoad=-side;
        const ids=[],deltas=[];
        for(let i=0;i<n;i++){
          const a=first[i],b=second[i];
          const left=a[axis]<=line&&line<a[axis]+a[size]?a[cross]:0;
          const right=b[axis]<=line&&line<b[axis]+b[size]?b[cross]:0;
          baseLoad+=left;
          if(left!==right){ids.push(i);deltas.push(right-left);}
        }
        const low=baseLoad+deltas.reduce((a,v)=>a+Math.min(0,v),0);
        const high=baseLoad+deltas.reduce((a,v)=>a+Math.max(0,v),0);
        if(high<=0)continue;
        if(low>=0){
          constant+=profileWeight*baseLoad;
          ids.forEach((id,j)=>{unary[id]+=profileWeight*deltas[j];});
          continue;
        }
        if(ids.length>widthLimit+1)return {status:"width limit",maxWidth:ids.length-1};
        const values=new Float64Array(2**ids.length);
        for(let mask=0;mask<values.length;mask++){
          let l=baseLoad;
          for(let j=0;j<ids.length;j++)if(mask&(1<<j))l+=deltas[j];
          values[mask]=profileWeight*Math.max(0,l);
        }
        for(const i of ids)for(const j of ids)if(i!==j)adj[i].add(j);
        add(ids,values);projectionCount++;
      }
    }
  }
  for(let i=0;i<n;i++)add([i],[0,unary[i]]);
  const live=new Set(first.map((_,i)=>i));
  while(live.size){
    let index=-1,priority=Infinity;
    for(const i of live){
      const ns=[...adj[i]];let fill=0;
      for(let j=0;j<ns.length;j++)for(let k=0;k<j;k++)if(!adj[ns[j]].has(ns[k]))fill++;
      const rank=fill*100+ns.length;
      if(rank<priority){priority=rank;index=i;}
    }
    const neighbors=[...adj[index]];
    const m=neighbors.length;
    maxWidth=Math.max(m,maxWidth);
    if(m>widthLimit)return {status:"width limit",maxWidth};
    const places=new Map(neighbors.map((k,j)=>[k,j]));
    const involved=[...buckets[index]].map(f=>{
      const local=f.ids.map(k=>k===index?-1:places.get(k));
      if(local.some(i=>i===undefined))throw Error("Broken elimination graph");
      for(const i of f.ids)buckets[i].delete(f);
      return {table:f.table,local};
    });
    const choices=new Uint8Array(2**m),value=new Float64Array(2**m);
    for(let mask=0;mask<value.length;mask++){
      let zero=0,one=0;
      for(const f of involved){
        let off0=0,off1=0;
        for(let j=0;j<f.local.length;j++){
          const p=f.local[j];
          if(p===-1)off1+=2**j;
          else if(mask&(1<<p)){off0+=2**j;off1+=2**j;}
        }
        zero+=f.table[off0];one+=f.table[off1];
      }
      const b=one<zero||(preferSecond&&one===zero);
      choices[mask]=Number(b);value[mask]=b?one:zero;
    }
    for(const i of neighbors){
      adj[i].delete(index);
      for(const j of neighbors)if(i!==j)adj[i].add(j);
    }
    live.delete(index);stack.push({index,neighbors,choices});
    if(m)add(neighbors,value);else constant+=value[0];
  }
  const bits=new Uint8Array(n);
  for(let b=stack.length-1;b>=0;b--){
    const {index,neighbors,choices}=stack[b];
    let mask=0;for(let j=0;j<neighbors.length;j++)mask|=bits[neighbors[j]]<<j;
    bits[index]=choices[mask];
  }
  const tiles=first.map((t,i)=>(bits[i]?second[i]:t).slice());
  let actual=0,weighted=0;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const area=intersection(tiles[i],tiles[j]);actual+=area;weighted+=area*(weights?.[i*n+j]??1);
  }
  let projected=0;
  if(profileWeight){
    for(const axis of [1,2]){
      const load=new Int32Array(side);
      for(const t of tiles)for(let j=t[axis];j<t[axis]+t[axis+2];j++)load[j]+=t[axis===1?4:3];
      for(const w of load)projected+=Math.max(0,w-side);
    }
    weighted+=profileWeight*projected;
  }
  if(weighted!==constant)throw Error("The reconstructed fusion has a different area");
  return {status:"optimal",score:actual,weighted,tiles,maxWidth,projected,projectionCount};
}

export function searchFusion(side, base, {seed=1,steps=1400,profiles=true}={}) {
  let state=seed>>>0;
  const rand=()=>((state=(Math.imul(1664525,state)+1013904223)>>>0)/4294967296);
  const integer=m=>Math.floor(rand()*m);
  const n=base.length,copy=a=>a.map(r=>r.slice());
  let current=copy(base),best=copy(base),cost=0,age=0,width=0,skipped=0;
  const history=[], weights=new Float64Array(n*n).fill(1);
  const wkey=(i,j)=>Math.max(i,j)*n+Math.min(i,j);
  function clamp(k,lo,hi){return Math.min(hi,Math.max(lo,k));}
  function place(t,x,y,w,h){return [t[0],clamp(x,0,side-w),clamp(y,0,side-h),w,h];}
  function pairs(ts){
    const rows=[];
    for(let i=0;i<n;i++)for(let j=0;j<i;j++){
      const a=intersection(ts[i],ts[j]);if(a)rows.push([i,j,a]);
    }
    return rows;
  }
  cost=pairs(current).reduce((s,r)=>s+r[2],0);
  for(let step=0;step<steps&&cost>0;step++){
    const mode=step%10,dx=integer(2)?1:-1,dy=integer(2)?1:-1,amount=1+integer(age>24?6:3);
    const active=pairs(current),target=active[integer(active.length)];
    if(!target){cost=0;best=copy(current);break;}
    if(step%7===0){
      const priced=active.map(([i,j,a])=>[wkey(i,j),a*(.7+rand()*.6)/weights[wkey(i,j)]]).sort((a,b)=>b[1]-a[1]);
      weights[priced[0][0]]++;
    }
    let proposal;
    if(mode===0||mode===1||mode===2){
      // Translate any subset by the same direction, including a diagonal.
      proposal=current.map(t=>place(t,t[1]+(mode!==1?dx*amount:0),t[2]+(mode!==0?dy*amount:0),t[3],t[4]));
    }else if(mode===3){
      proposal=current.map(t=>place(t,t[1]+(integer(2)?t[3]-t[4]:0),t[2]+(integer(2)?t[4]-t[3]:0),t[4],t[3]));
    }else if(mode===4){
      proposal=copy(best);
    }else if(mode===5||mode===6){
      const f=current[target[integer(2)]],fx=f[1]+f[3]/2,fy=f[2]+f[4]/2;
      proposal=current.map(t=>{
        const ux=Math.sign(t[1]+t[3]/2-fx)*dx,uy=Math.sign(t[2]+t[4]/2-fy)*dy;
        let w=t[3],h=t[4];if(rand()<.17)[w,h]=[h,w];
        return place(t,t[1]+(mode===5?ux:integer(3)-1)*amount,t[2]+(mode===6?uy:integer(3)-1)*amount,w,h);
      });
    }else{
      proposal=current.map((t,i)=>{
        let min=Infinity, pick=t;
        for(let z=0;z<18;z++){
          let w=t[3],h=t[4];if(rand()<.4)[w,h]=[h,w];
          let x=t[1]+integer(2*amount+3)-amount-1,y=t[2]+integer(2*amount+3)-amount-1;
          if(z%3===0){const q=current[integer(n)];let snaps=[q[1]-w,q[1]+q[3],q[1],q[1]+q[3]-w];const u=snaps[integer(4)];if(Math.abs(u-t[1])<=amount+4)x=u;}
          if(z%3===1){const q=current[integer(n)];let snaps=[q[2]-h,q[2]+q[4],q[2],q[2]+q[4]-h];const v=snaps[integer(4)];if(Math.abs(v-t[2])<=amount+4)y=v;}
          const candidate=place(t,x,y,w,h);let penalty=rand()*.1;
          for(let j=0;j<n;j++)if(j!==i)penalty+=intersection(candidate,current[j])*weights[wkey(i,j)];
          if(penalty<min){min=penalty;pick=candidate;}
        }
        return pick;
      });
    }
    let profileWeight=0;
    if(profiles && step%5===0){
      const pivot=current[target[integer(2)]];
      const distances=current.map((t,i)=>[i,Math.abs(t[1]+t[3]/2-pivot[1]-pivot[3]/2)+
        Math.abs(t[2]+t[4]/2-pivot[2]-pivot[4]/2)+rand()*25]);
      distances.sort((a,b)=>a[1]-b[1]);
      const active=new Set(distances.slice(0,12).map(([i])=>i));
      proposal=proposal.map((p,i)=>active.has(i)?p:current[i]);
      profileWeight=1+integer(5);
    }
    const out=fusePlacements(current,proposal,{preferSecond:rand()<.68,weights,side,profileWeight,widthLimit:12});
    width=Math.max(width,out.maxWidth);
    if(out.status!=="optimal"){skipped++;continue;}
    current=out.tiles;age++;
    if(out.score<cost){cost=out.score;best=copy(current);history.push([step,cost]);age=0;}
    if(age>=120){current=copy(best);age=0;weights.fill(1);}
  }
  return {overlap:cost,tiles:best,history,maxWidth:width,skipped};
}
