import {pairKProfiles,verifyDirectionTable} from './orbit-profiles.mjs';
function placeK(L,T,first,second,setting,limit=1e8){
 const n=L.M.length,V=L.V,rem=[0,1,2,3,4,5].filter(x=>x!==first&&x!==second),sel=Array(6).fill(null),mask=a=>{let s=0;for(let x of a){let v=1<<x;if(s&v)return 0;s|=v;}return s;},diff=(a,b)=>mask(a.map((x,i)=>(b[i]-x+11)%11)),cache=new Map;
 const a=Math.floor(setting/20),b=setting%20,anchor=L.table[first][second].get(mask(T));if(!anchor||!(anchor[a]>>b&1))return null;
 const stats={partialProfiles:0,attempts:0,partialCharts:0,dead:0},S=Array(6).fill(null);let hit=null,stopped=false;
 const seq=[];function perm(pr){if(pr.length===T.length){seq.push(pr);return;}for(let i=1;i<11;i++)if(!pr.includes(i))perm([...pr,i]);}perm([0]);
 sel[first]={l:first,p:a,v:Array(T.length).fill(0)};sel[second]={l:second,p:b,v:T};S[first]=Array.from({length:n},(_,r)=>L.M[r][first]?0:-1);
 function tile(i,j,m,x,y){const key=((((i*6+j)*2048+m)*20+x)*20+y);if(cache.has(key))return cache.get(key);const q=pairKProfiles(V[i][x],V[j][y],2047^m,true);cache.set(key,q);return q;}
 function placements(newPoint,earlier){let constraints=[];const j=newPoint.l;for(let i of earlier){const prev=sel[i],dl=diff(prev.v,newPoint.v),rows=tile(i,j,dl,prev.p,newPoint.p).map(entries=>entries.map(([r,d])=>[r,(S[i][r]+d)%11]));if(!rows.length)return[];constraints.push(rows);}
 constraints.sort((g,q)=>g.length-q.length);const assignments=[],h=Array(n).fill(-1);function merge(level){if(level===constraints.length){assignments.push(h.map((x,r)=>x<0&&L.M[r][j]?0:x));return;}
  for(const z of constraints[level]){if(z.some(([r,v])=>h[r]>=0&&h[r]!==v))continue;const unset=[];for(const[r,v]of z)if(h[r]<0){unset.push(r);h[r]=v;}merge(level+1);for(const r of unset)h[r]=-1;}}
 merge(0);return assignments;}
 function visit(earlier,pools){if(hit||stopped)return;stats.partialCharts++;
   if(!pools.length){const full=sel.map((q,l)=>q),rs=Array.from({length:T.length},(_,k)=>full.map((q,l)=>11*l+q.v[k]));for(let r=0;r<n;r++){const q=[];for(let l=0;l<6;l++)for(const v of V[l][sel[l].p][r])q.push(11*l+(v+S[l][r])%11);rs.push(q);}verifyDirectionTable(rs);hit={sel:sel.slice(),shifts:S.slice(),blocks:rs};return;}
   const [pool,...more]=pools;for(const x of pool){if(++stats.attempts>limit){stopped=true;return;}const opts=placements(x,earlier);if(!opts.length){stats.dead++;continue;}stats.partialProfiles++;const next=more.map(dom=>dom.filter(y=>{const h=L.table[x.l][y.l].get(diff(x.v,y.v));return h&&(h[x.p]>>y.p&1);}));if(next.some(q=>!q.length))continue;next.sort((u,v)=>u.length-v.length);sel[x.l]=x;for(const shifts of opts){S[x.l]=shifts;visit([...earlier,x.l],next);if(hit||stopped)return;}sel[x.l]=null;S[x.l]=null;}}
 const pools=rem.map(j=>{const q=[];for(const v of seq){const r=L.table[first][j].get(mask(v)),s=L.table[second][j].get(diff(T,v));if(r&&s)for(let k=r[a]&s[b];k;k&=k-1)q.push({l:j,p:31-Math.clz32(k&-k),v});}return q;}).sort((p,q)=>p.length-q.length);
 for(const shifts of placements(sel[second],[first])){S[second]=shifts;visit([first,second],pools);if(hit||stopped)break;}return{stats,stopped,hit};
}
function placeDirectK(L,T,first,second,setting,limit=1e8){
 const n=L.M.length,V=L.V,rem=[0,1,2,3,4,5].filter(x=>x!==first&&x!==second),sel=Array(6).fill(null),mask=a=>{let s=0;for(let x of a){let v=1<<x;if(s&v)return 0;s|=v;}return s;},diff=(a,b)=>mask(a.map((x,i)=>(b[i]-x+11)%11)),cache=new Map;
 const a=Math.floor(setting/20),b=setting%20,anchor=L.table[first][second].get(mask(T));if(!anchor||!(anchor[a]>>b&1))return null;
 const stats={partialProfiles:0,attempts:0,partialCharts:0,dead:0},S=Array(6).fill(null);let hit=null,stopped=false;
 const seq=[];function perm(pr){if(pr.length===T.length){seq.push(pr);return;}for(let i=1;i<11;i++)if(!pr.includes(i))perm([...pr,i]);}perm([0]);
 sel[first]={l:first,p:a,v:Array(T.length).fill(0)};sel[second]={l:second,p:b,v:T};S[first]=Array.from({length:n},(_,r)=>L.M[r][first]?0:-1);
 function tile(i,j,m,x,y){const key=((((i*6+j)*2048+m)*20+x)*20+y);if(cache.has(key))return cache.get(key);const q=pairKProfiles(V[i][x],V[j][y],2047^m,true);cache.set(key,q);return q;}
 function placements(newPoint,earlier){
 const layer=newPoint.l, domain=[];
 const reserved=earlier.map(i=>diff(sel[i].v,newPoint.v));
 for(let row=0;row<n;row++)if(L.M[row][layer]){
  const graphs=earlier.flatMap((u,pos)=>{
   if(!L.M[row][u])return[];
   const before=sel[u],key=[u,layer,before.p,newPoint.p,row].join(',');
   if(!cache.has(key)){const A=V[u][before.p][row],B=V[layer][newPoint.p][row];let raw=0;
    for(const x of A)for(const y of B){const v=1<<((y-x+11)%11);if(raw&v){raw=-1;break;}raw|=v;}
    const rotations=[];for(let h=0;h<11;h++){rotations.push(raw);if(raw>=0)raw=((raw<<1)&2047)|(raw>>10);}cache.set(key,rotations);}
   return [{pos,shift:S[u][row],rect:cache.get(key)}];
  });
  const options=[];for(let z=0;z<(graphs.length?11:1);z++){const bits=graphs.map(g=>g.rect[(z-g.shift+11)%11]);if(bits.every((m,j)=>m>=0&&!(m&reserved[graphs[j].pos])))options.push({z,bits});}if(!options.length)return [];
  domain.push({row,graphs,options});
 }
 domain.sort((a,b)=>a.options.length-b.options.length);const solutions=[],v=Array(n).fill(-1);
 function assign(index){if(index===domain.length){if(!reserved.every(c=>c===2047))throw Error('missing cross differences');solutions.push(v.slice());return;}
  const {row,graphs,options}=domain[index];for(const o of options){if(o.bits.some((b,j)=>b&reserved[graphs[j].pos]))continue;
   for(let j=0;j<graphs.length;j++)reserved[graphs[j].pos]|=o.bits[j];v[row]=o.z;assign(index+1);v[row]=-1;for(let j=0;j<graphs.length;j++)reserved[graphs[j].pos]^=o.bits[j];
  }
 }assign(0);return solutions;
 } function visit(earlier,pools){if(hit||stopped)return;stats.partialCharts++;
   if(!pools.length){const full=sel.map((q,l)=>q),rs=Array.from({length:T.length},(_,k)=>full.map((q,l)=>11*l+q.v[k]));for(let r=0;r<n;r++){const q=[];for(let l=0;l<6;l++)for(const v of V[l][sel[l].p][r])q.push(11*l+(v+S[l][r])%11);rs.push(q);}verifyDirectionTable(rs);hit={sel:sel.slice(),shifts:S.slice(),blocks:rs};return;}
   const [pool,...more]=pools;for(const x of pool){if(++stats.attempts>limit){stopped=true;return;}const opts=placements(x,earlier);if(!opts.length){stats.dead++;continue;}stats.partialProfiles++;const next=more.map(dom=>dom.filter(y=>{const h=L.table[x.l][y.l].get(diff(x.v,y.v));return h&&(h[x.p]>>y.p&1);}));if(next.some(q=>!q.length))continue;next.sort((u,v)=>u.length-v.length);sel[x.l]=x;for(const shifts of opts){S[x.l]=shifts;visit([...earlier,x.l],next);if(hit||stopped)return;}sel[x.l]=null;S[x.l]=null;}}
 const pools=rem.map(j=>{const q=[];for(const v of seq){const r=L.table[first][j].get(mask(v)),s=L.table[second][j].get(diff(T,v));if(r&&s)for(let k=r[a]&s[b];k;k&=k-1)q.push({l:j,p:31-Math.clz32(k&-k),v});}return q;}).sort((p,q)=>p.length-q.length);
 for(const shifts of placements(sel[second],[first])){S[second]=shifts;visit([first,second],pools);if(hit||stopped)break;}return{stats,stopped,hit};
}
export {placeK,placeDirectK};
