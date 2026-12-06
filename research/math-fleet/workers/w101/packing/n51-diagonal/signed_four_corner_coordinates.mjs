import fs from "node:fs";
import zlib from "node:zlib";
import crypto from "node:crypto";
import {pathToFileURL} from "node:url";

export function fourCornerSearch(side,K,hrows,vrows,opt){
  if(side%2||K.length>=31||K.at(-1)>=side)throw Error("invalid board");
  const fromEmpty=opt.fromEmpty===true;
  if(fromEmpty && (opt.order || opt.bottomIndex!==undefined || opt.draws!==1))
    throw Error("Empty-board mode expects one unrestricted coordinate search");
  // Fixed coordinates break transpose symmetry unless the fixed layout is
  // transformed as well. Keeping both largest-tile orientations is exact.
  const preferred = opt.preferred ?? [];
  if(preferred.length && (!fromEmpty || opt.fixed?.length || !Number.isInteger(opt.maxMoved) || opt.maxMoved<0))
    throw Error("Preferred-coordinate radius expects a fresh board and a nonnegative radius");
  const fixedGeometry=fromEmpty && Boolean(opt.fixed?.length || preferred.length);
  const n=K.length,full=(1<<n)-1,square=(1n<<BigInt(side))-1n;
  const bitIndex=x=>31-Math.clz32(x), columnBits=Array.from({length:side+1},(_,i)=>1n<<BigInt(i));
  const masks=Array.from({length:side+1},(_,x)=>Array.from({length:K.at(-1)+2},(_,w)=>((1n<<BigInt(w))-1n)<<BigInt(x)));
  const preferredRows=preferred.map(([k,x,y,w,h])=>{
    const j=K.indexOf(k);
    if(j<0 || Math.min(w,h)!==k || Math.max(w,h)!==k+1 || x<0 || y<0 || x+w>side || y+h>side)
      throw Error("Invalid preferred coordinate");
    return {j,x,y,w,h,bit:1<<j};
  });
  if(new Set(preferredRows.map(t=>t.j)).size!==preferredRows.length)throw Error("Repeated preference");
  const moveCache=new Map();
  function moves(j,x,y,w,h){
    const key=(((j*side+x)*side+y)*2)+(w>K[j]);
    let mask=moveCache.get(key);if(mask!==undefined)return mask;
    mask=0;
    for(const t of preferredRows){
      const moved=t.j===j ? (x!==t.x||y!==t.y||w!==t.w||h!==t.h) :
        (x<t.x+t.w&&t.x<x+w&&y<t.y+t.h&&t.y<y+h);
      if(moved)mask|=t.bit;
    }
    moveCache.set(key,mask);return mask;
  }
  function overRadius(mask){
    for(let i=0;i<opt.maxMoved&&mask;i++)mask&=mask-1;
    return mask!==0;
  }
  let state=opt.seed>>>0;function rand(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;}
  const stats={draws:0,compatible:0,exhausted:0,limited:0,nodes:0,cutFails:0,stripeFails:0,cornerFails:0,minRemaining:n};
  let witness=null,near=null,projections=new Map(),traces=new Map();
  function first(z){let n=0;while(!(z&4294967295n)){z>>=32n;n+=32;}return n+bitIndex(Number(z&-z));}
  function spans(row){let values=traces.get(row);if(values!==undefined)return values;
    let v=0n,q=row;
    while(q){const start=first(q),len=first(~(q>>BigInt(start)));v|=columnBits[len];q&=~((columnBits[len]-1n)<<BigInt(start));}
    if(traces.size>150000)traces.clear();traces.set(row,v);return v;
  }
  function sums(rem){let got=projections.get(rem);if(got)return got;
    let hw=1n,vh=1n,ww=1n,tot=0;const mod=(square<<1n)|1n;
    for(let q=rem;q;q&=q-1){const j=bitIndex(q&-q),k=K[j],a=BigInt(k),b=BigInt(k+1);
      hw=(hw|(hw<<a)|(j+1<n||fixedGeometry?hw<<b:0n))&mod;vh=(vh|(vh<<b)|(j+1<n||fixedGeometry?vh<<a:0n))&mod;
      const w=(k+1)>>1;ww|=ww<<BigInt(w);tot+=w;
    }
    got=[hw,vh,ww,tot];if(projections.size>120000)projections.clear();projections.set(rem,got);return got;
  }
  const moduli=opt.diagonalModuli??[3,4,5,7];
  const colors=moduli.map(p=>{
    // Shift a cyclic histogram separately in the two diagonal directions. Terms
    // involving a full p-block are constant across all residues and cancel.
    function profile(u,v){
      const h=new Int16Array(p);for(let i=0;i<u%p;i++)for(let j=0;j<v%p;j++)h[(i+j)%p]++;
      const m=Math.min(...h);return [...h].map(n=>n-m);
    }
    function windows(h){const vals=[];for(let k=1;k<=p/2;k++)for(let a=0;a<p;a++){
      let v=0;for(let j=0;j<k;j++)v+=h[(a+j)%p];vals.push(v);}
      return vals;
    }
    const tiles=K.map(k=>windows(profile(k,k+1))),ds=windows(profile(side,side));
    const count=ds.length;
    // The independent uniform constants differ between the full square and
    // its normalized individual tiles. Recover their difference by total mass.
    const base=(tiles.reduce((n,t)=>n+t.slice(0,p).reduce((a,b)=>a+b,0),0)-ds.slice(0,p).reduce((a,b)=>a+b,0))/p;
    if(!Number.isInteger(base))throw Error("diagonal residue mismatch");
    const capA=new Int32Array(count),capB=new Int32Array(count),lo=new Int32Array(count),hi=new Int32Array(count);
    const ranges=tiles.map(t=>{const a=[],b=[];for(let s=0;s<count;s+=p){const slice=t.slice(s,s+p);a.push(Math.min(...slice));b.push(Math.max(...slice));}return [a,b];});
    for(let s=0;s<count;s++){const len=(s/p|0)+1,a=s%p,offset=s-a;
      capA[s]=base*len+ds[s];
      capB[s]=base*len+ds[offset+(a+(side-1)%p)%p];
      for(const [a,b] of ranges){lo[s]+=a[len-1];hi[s]+=b[len-1];}
    }
    return {p,count,tiles,ranges,capA,capB,lo,hi};
  });
  function markColor(j,x,y,h,sign){
    for(const {p,count,tiles,ranges,capA,capB,lo,hi} of colors){
      const t=tiles[j],pA=(x+y)%p,pB=((x-y-h+1)%p+p)%p,[low,high]=ranges[j];
      for(let s=0;s<count;s+=p){const z=s/p;
        for(let a=0;a<p;a++){const i=s+a;capA[i]-=sign*t[s+(a-pA+p)%p];capB[i]-=sign*t[s+(a-pB+p)%p];lo[i]-=sign*low[z];hi[i]-=sign*high[z];}}
    }
  }
  function colorOK(){for(const {capA,capB,lo,hi,count} of colors)for(let i=0;i<count;i++){
    if(capA[i]<lo[i]||capA[i]>hi[i]||capB[i]<lo[i]||capB[i]>hi[i])return false;}
    return true;
  }
  function filter(arr,b,rot,on){if(fromEmpty)return arr;return arr.filter(([m,f])=>!!(m&b)===on&&(!on||!!(f&b)===rot));}
  for(let draw=0;draw<opt.draws;draw++){
    stats.draws++;
    const e=fromEmpty?[0,0]:hrows[opt.bottomIndex??Math.floor(rand()*hrows.length)], order=[];
    for(let b=e[0];b;b&=b-1)order.push(bitIndex(b&-b));
    if(opt.order)order.splice(0,order.length,...opt.order);
    else for(let i=order.length-1;i>0;i--){const j=Math.floor(rand()*(i+1));[order[i],order[j]]=[order[j],order[i]];}
    const bL=1<<order[0],bR=1<<order.at(-1);
    let L=vrows.filter(r=>(r[0]&e[0])===bL&&((r[1]^e[1])&bL)),R=vrows.filter(r=>(r[0]&e[0])===bR&&((r[1]^e[1])&bR)),T=hrows.filter(r=>!(r[0]&e[0]));
    if(fromEmpty)L=R=T=[[0,0]];
    if(!L.length||!R.length||!T.length)continue;
    stats.compatible++;
    const rows=Array(side).fill(square),cols=Array(side).fill(square),placed=[];
    function toggle(x,y,w,h){const a=masks[x][w],b=masks[y][h];for(let i=y;i<y+h;i++)rows[i]^=a;for(let i=x;i<x+w;i++)cols[i]^=b;}
    let x0=0,sx=0,sy=0,initial=0;
    function stripe(k,x,y,w,h){const q=(k+1)>>1;return [w%2?(x%2?-q:q):0,h%2?(y%2?-q:q):0];}
    for(const j of order){const k=K[j],w=k+!!(e[1]&(1<<j)),h=2*k+1-w;if(!opt.onlyBottomCorners||j===order[0]||j===order.at(-1)){placed.push([k,x0,0,w,h]);toggle(x0,0,w,h);const st=stripe(k,x0,0,w,h);sx+=st[0];sy+=st[1];initial|=1<<j;}x0+=w;}
    if(opt.fixed){for(const t of opt.fixed){const [k,x,y,w,h]=t,j=K.indexOf(k),bit=1<<j;
        if(initial&bit){if(!placed.some(a=>a.every((v,i)=>v===t[i])))throw Error("fixed bottom disagrees");continue;}
        if(j<0||!((w===k&&h===k+1)||(w===k+1&&h===k))||x<0||y<0||x+w>side||y+h>side||!fixedGeometry&&j+1===n&&w!==k)throw Error("invalid fixed tile");
        if(!fromEmpty&&((y===0)!==!!(e[0]&bit)||(y===0&&(w>k)!==!!(e[1]&bit))))throw Error("wrong bottom for fixed tile");
        const m=masks[x][w];for(let a=y;a<y+h;a++)if((rows[a]&m)!==m)throw Error("overlapping fixed tiles");
        L=filter(L,bit,h>k,x===0);R=filter(R,bit,h>k,x+w===side);T=filter(T,bit,w>k,y+h===side);
        placed.push(t.slice());toggle(x,y,w,h);const st=stripe(k,x,y,w,h);sx+=st[0];sy+=st[1];initial|=bit;
      }}
    if(!L.length||!R.length||!T.length)continue;
    let work=0,cut=false;
    function dfs(rem,le,ri,to,ax,ay,displaced=0){
      if(++work>opt.cap){cut=true;return false;}
      stats.nodes++;stats.minRemaining=Math.min(stats.minRemaining,n-placed.length);
      if(!rem){witness=placed.map(t=>t.slice());return true;}
      const [hw,vh,ww,tot]=sums(rem);
      function signed(v){const t=tot+v;return t>=0&&t<=2*tot&&t%2===0&&!!(ww&(1n<<BigInt(t/2)));}
      if(!colorOK()||!signed(ax+ay)||!signed(ax-ay)){stats.stripeFails++;return false;}
      let prev=null;for(const line of rows)if(line!==prev){if(spans(line)&~hw){stats.cutFails++;return false;}prev=line;}
      prev=null;for(const line of cols)if(line!==prev){if(spans(line)&~vh){stats.cutFails++;return false;}prev=line;}
      const components=[];
      let previous=[];
      for(let y=0;y<side;){let yy=y+1;while(yy<side&&rows[yy]===rows[y])yy++;
        let entries=[],q=rows[y];while(q){const x=first(q),w=first(~(q>>BigInt(x))),right=x+w,dy=yy-y;
          const i=components.length;components.push({parent:i,area:w*dy,delta:(w%2&&dy%2)?((x+y)%2?-1:1):0,x0:x,x1:right,y0:y,y1:yy});
          function leader(j){while(components[j].parent!==j){components[j].parent=components[components[j].parent].parent;j=components[j].parent;}return j;}
          for(const old of previous)if(x<old.right&&old.x<right){const a=leader(i),b=leader(old.i);if(a!==b)components[b].parent=a;}
          entries.push({x,right,i});q&=~((columnBits[w]-1n)<<BigInt(x));}
        previous=entries;y=yy;
      }
      const groups=new Map();
      for(let i=0;i<components.length;i++){let j=i;while(components[j].parent!==j)j=components[j].parent;let data=groups.get(j),z=components[i];
        if(!data){data={area:0,delta:0,x0:side,y0:side,x1:0,y1:0};groups.set(j,data);}
        data.area+=z.area;data.delta+=z.delta;data.x0=Math.min(data.x0,z.x0);data.y0=Math.min(data.y0,z.y0);data.x1=Math.max(data.x1,z.x1);data.y1=Math.max(data.y1,z.y1);
      }
      if(groups.size>1){for(const z of groups.values()){
          if(z.delta!==0||z.area%2){stats.cutFails++;return false;}
          let span=1n,goal=1n<<BigInt(z.area/2),gmask=(goal<<1n)-1n,max=Math.min(z.x1-z.x0,z.y1-z.y0);
          for(let q=rem;q;q&=q-1){const j=bitIndex(q&-q),k=K[j];if(k>max||k*(k+1)>z.area)continue;
            span=(span|(span<<BigInt(k*(k+1)/2)))&gmask;if(span&goal)break;}
          if(!(span&goal)){stats.cutFails++;return false;}
      }}
      // Check exact residual permutations on each exposed section of a side.
      function checkSide(tables,dir){
        if(fromEmpty||tables.length>32)return tables;
        const edge=dir===0?cols[0]:dir===1?cols[side-1]:dir===2?rows[side-1]:rows[0];
        if(!edge)return tables;
        return tables.filter(([used,f])=>{
          function put(free,avail){
            if(!free)return !avail;const p=first(free);
            for(let q=avail;q;q&=q-1){const bit=q&-q,j=bitIndex(bit),k=K[j],length=k+!!(f&bit),depth=2*k+1-length;
              if(p+length>side)continue;const span=masks[p][length];
              if((free&span)!==span)continue;
              let ok=true;
              if(dir<2){const x=dir?side-depth:0,mask=masks[x][depth];
                for(let z=p;z<p+length;z++)if((rows[z]&mask)!==mask){ok=false;break;}}
              else{const start=dir===2?side-depth:0;for(let z=start;z<start+depth;z++)if((rows[z]&span)!==span){ok=false;break;}}
              if(ok&&put(free^span,avail^bit))return true;
            }
            return false;
          }
          return put(edge,used&rem);
        });
      }
      if(!checkSide([e],3).length){stats.cornerFails++;return false;}
      le=checkSide(le,0);if(!le.length){stats.cornerFails++;return false;}
      ri=checkSide(ri,1);if(!ri.length){stats.cornerFails++;return false;}
      to=checkSide(to,2);if(!to.length){stats.cornerFails++;return false;}
      function masksFor(tables){if(fromEmpty)return [full,full,full];let fixed=full,short=0,long=0;for(const [used,flip] of tables){fixed&=used;short|=used&~flip;long|=used&flip;}return [~fixed,short,long];}
      const lm=masksFor(le),rm=masksFor(ri),tm=masksFor(to),bm=fromEmpty?[full,full,full]:[~e[0],e[0]&~e[1],e[0]&e[1]];
      let best=null,bound=n*2+1;
      // A remaining tile covering an empty convex corner is forced to have its two indicated sides there.
      for(let y=0;y<side;y++){const row=rows[y];if(!row)continue;
        for(const dy of [-1,1]){const adj=y-dy,local=row&~(adj>=0&&adj<side?rows[adj]:0n);if(!local)continue;
          for(const dx of [-1,1]){let cells=local&~(dx===1?row<<1n:row>>1n);
            while(cells){const one=cells&-cells,xx=first(one);cells^=one;
              let opts=[];
              for(let f=0;f<2;f++){
                let low=-1,hi=n;
                while(low+1<hi){const m=(low+hi)>>1,k=K[m],w=k+f,h=k+1-f,
                  x=dx===1?xx:xx-w+1,yy=dy===1?y:y-h+1;
                  let ok=x>=0&&yy>=0&&x+w<=side&&yy+h<=side;
                  if(ok){const mask=masks[x][w];for(let j=yy;j<yy+h;j++)if((rows[j]&mask)!==mask){ok=false;break;}}
                  if(ok)low=m;else hi=m;
                }
                for(let q=rem&((1<<(low+1))-1);q;q&=q-1){const j=bitIndex(q&-q);if(!fixedGeometry&&j+1===n&&f)continue;
                  const k=K[j],w=k+f,h=k+1-f,x=dx===1?xx:xx-w+1,yy=dy===1?y:y-h+1;
                  const bit=1<<j;
                  if(!(bm[yy===0?1+(w>k):0]&bit) || !(lm[x===0?1+(h>k):0]&bit) || !(rm[x+w===side?1+(h>k):0]&bit) || !(tm[yy+h===side?1+(w>k):0]&bit))continue;
                  if(preferredRows.length&&overRadius(displaced|moves(j,x,yy,w,h)))continue;
                  opts.push([j,x,yy,w,h]);
                }
              }
              if(!opts.length){stats.cornerFails++;return false;}
              if(opts.length<bound){bound=opts.length;best=opts;}
            }
          }
        }
      }
      if(!best)throw Error("no free corner");
      if(opt.saveNear){let area=0;for(let q=rem;q;q&=q-1){const k=K[bitIndex(q&-q)];area+=k*(k+1);}
        if(!near||near.area>area)near={area,labels:K.filter((_,j)=>rem&(1<<j)),tiles:placed.map(t=>t.slice()),order:order.slice(),bottomRow:e.slice()};}
      for(let i=best.length-1;i>0;i--){const j=Math.floor(rand()*(i+1));[best[i],best[j]]=[best[j],best[i]];}
      if(opt.largeFirst)best.sort((a,b)=>b[0]-a[0]);
      for(const [j,x,y,w,h] of best){
        const k=K[j],bit=1<<j,vl=h>k,hl=w>k;
        const el=filter(le,bit,vl,x===0);if(!el.length)continue;
        const er=filter(ri,bit,vl,x+w===side);if(!er.length)continue;
        const et=filter(to,bit,hl,y+h===side);if(!et.length)continue;
        placed.push([k,x,y,w,h]);toggle(x,y,w,h);const s=stripe(k,x,y,w,h);
        markColor(j,x,y,h,1);if(dfs(rem^bit,el,er,et,ax+s[0],ay+s[1],preferredRows.length?displaced|moves(j,x,y,w,h):0))return true;markColor(j,x,y,h,-1);
        toggle(x,y,w,h);placed.pop();if(cut)break;
      }
      return false;
    }
    for(const [k,x,y,w,h] of placed)markColor(K.indexOf(k),x,y,h,1);
    if(dfs(full^initial,L,R,T,sx,sy))break;
    for(const [k,x,y,w,h] of placed)markColor(K.indexOf(k),x,y,h,-1);
    if(cut)stats.limited++;else stats.exhausted++;
  }
  if(witness){const v=new Uint8Array(side*side),keys=new Set();for(const [k,x,y,w,h] of witness){
    if(!K.includes(k)||keys.has(k)||!((w===k&&h===k+1)||(w===k+1&&h===k))||x<0||y<0||x+w>side||y+h>side)throw Error("wrong witness");keys.add(k);
    for(let i=y;i<y+h;i++)for(let a=x;a<x+w;a++){if(v[i*side+a])throw Error("overlap");v[i*side+a]=1;}}
    if(v.includes(0)||keys.size!==n)throw Error("gap");}
  return {stats,near,witness};
}

export function repairTrials(side,K,H,V,near,solver,opts){
  const grid=new Int16Array(side*side).fill(-1),T=near.tiles;
  for(let i=0;i<T.length;i++){const [k,x,y,w,h]=T[i];for(let yy=y;yy<y+h;yy++)for(let xx=x;xx<x+w;xx++){const p=yy*side+xx;if(grid[p]!==-1)throw Error("overlap");grid[p]=i;}}
  let bm=0,bf=0;
  for(const [k,x,y,w,h] of T)if(!y){const b=1<<K.indexOf(k);bm|=b;if(w>k)bf|=b;}
  if(near.bottomRow){[bm,bf]=near.bottomRow;}const root=H.findIndex(([u,f])=>u===bm&&f===bf);
  if(root<0)throw Error("cannot infer bottom row");
  const adj=Array.from({length:T.length},()=>new Set()),front=new Set();
  for(let y=0;y<side;y++)for(let x=0;x<side;x++){let i=grid[y*side+x];if(i<0)continue;
    for(const [xx,yy] of [[x-1,y],[x+1,y],[x,y-1],[x,y+1]])if(xx>=0&&yy>=0&&xx<side&&yy<side){const j=grid[yy*side+xx];if(j<0)front.add(i);else if(i!==j)adj[i].add(j);}}
  const depth=T.map(()=>999),queue=[...front];for(const i of queue)depth[i]=0;for(let q=0;q<queue.length;q++){const i=queue[q];for(const j of adj[i])if(depth[j]>depth[i]+1){depth[j]=depth[i]+1;queue.push(j);}}
  const order=near.order??T.filter(t=>t[2]===0).sort((a,b)=>a[1]-b[1]).map(t=>K.indexOf(t[0]));
  let state=opts.seed>>>0;function rng(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;}
  let counts={trials:0,limited:0,nodes:0,closed:0},best=null,all=[];
  for(let i=0;i<opts.draws;i++){const num=opts.minRemoved+Math.floor(rng()*(opts.maxRemoved-opts.minRemoved+1));
    const rand=T.map((_,j)=>[j,rng()+depth[j]*opts.distanceWeight]).sort((a,b)=>a[1]-b[1]);
    const removed=new Set(rand.slice(0,num).map(x=>x[0])),fixed=T.filter((_,j)=>!removed.has(j));
    const r=solver(side,K,H,V,{seed:opts.seed+i,draws:1,cap:opts.cap,order,bottomIndex:root,onlyBottomCorners:true,largeFirst:i%3<2,saveNear:true,fixed});
    counts.trials++;counts.limited+=r.stats.limited;counts.nodes+=r.stats.nodes;counts.closed+=r.stats.exhausted;
    if(r.near&&(!best||r.near.area<best.area))best=r.near;
    if(r.witness)return {counts,best,witness:r.witness};
  }
  return {counts,best,witness:null};
}

export function knownInput(side,coordinates) {
 let T=coordinates.map(t=>t.slice()).sort((a,b)=>a[0]-b[0]);if(T.at(-1)[3]!==T.at(-1)[0])T=T.map(([k,x,y,w,h])=>[k,y,x,h,w]);
 let rows=Array.from({length:4},()=>[0,0]),order=[];
 for(let j=0;j<T.length;j++){const [k,x,y,w,h]=T[j];[y===0,y+h===side,x===0,x+w===side].forEach((c,i)=>{if(c){rows[i][0]|=1<<j;if((i<2?w:h)>k)rows[i][1]|=1<<j;}});if(y===0)order.push([x,j]);}
 return {side,labels:T.map(t=>t[0]),h:rows.slice(0,2),v:rows.slice(2),order:order.sort((a,b)=>a[0]-b[0]).map(z=>z[1])};
}

function decode(table) {
  const raw = zlib.gunzipSync(Buffer.from(table.base64_gzip, "base64"));
  if (raw.length !== 16 * table.count || crypto.createHash("sha256").update(raw).digest("hex") !== table.sha256) throw Error("invalid oriented table");
  const rows = [];
  for (let i = 0; i < raw.length; i += 16) {
    if (raw.readUInt32LE(i + 4) || raw.readUInt32LE(i + 12)) throw Error("exceeds mask size");
    rows.push([raw.readUInt32LE(i), raw.readUInt32LE(i + 8)]);
  }
  return rows;
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const [source, seed, draws, cap, seedPacking] = process.argv.slice(2);
  const data = JSON.parse(fs.readFileSync(source, "utf8"));
  const h = decode(data.horizontal), v = decode(data.vertical);
  const options = {seed: Number(seed), draws: Number(draws), cap: Number(cap), largeFirst: true, saveNear: true};
  if (![options.seed, options.draws, options.cap].every(Number.isInteger) || options.draws <= 0 || options.cap <= 0) throw Error("expected a seed and positive draw and budget counts");
  const result = seedPacking
    ? repairTrials(data.side, data.labels, h, v, JSON.parse(fs.readFileSync(seedPacking, "utf8")),
        fourCornerSearch, {...options, minRemoved: 2, maxRemoved: 8, distanceWeight: 0.3})
    : fourCornerSearch(data.side, data.labels, h, v, options);
  console.log(JSON.stringify(result));
}
