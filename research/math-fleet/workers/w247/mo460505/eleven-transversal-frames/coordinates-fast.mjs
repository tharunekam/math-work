import {pairKProfiles,verifyDirectionTable} from './orbit-profiles.mjs';
function placeKFast(L,T,first,second,setting,limit=1e8){
 const n=L.M.length,V=L.V,rem=[0,1,2,3,4,5].filter(x=>x!==first&&x!==second),sel=Array(6).fill(null),mask=a=>{let s=0;for(let x of a){let v=1<<x;if(s&v)return 0;s|=v;}return s;},diff=(a,b)=>mask(a.map((x,i)=>(b[i]-x+11)%11)),cache=L.coordinateCache??(L.coordinateCache=new Map);
 const a=Math.floor(setting/20),b=setting%20,anchor=L.table[first][second].get(mask(T));if(!anchor||!(anchor[a]>>b&1))return null;
 const stats={partialProfiles:0,attempts:0,partialCharts:0,dead:0},S=Array(6).fill(null);let hit=null,stopped=false;
 const seq=[];function perm(pr){if(pr.length===T.length){seq.push(pr);return;}for(let i=1;i<11;i++)if(!pr.includes(i))perm([...pr,i]);}perm([0]);
 sel[first]={l:first,p:a,v:Array(T.length).fill(0)};sel[second]={l:second,p:b,v:T};S[first]=Array.from({length:n},(_,r)=>L.M[r][first]?0:-1);
 function tile(i,j,m,x,y){const key=((((i*6+j)*2048+m)*20+x)*20+y);if(cache.has(key))return cache.get(key);const q=pairKProfiles(V[i][x],V[j][y],2047^m,true);cache.set(key,q);return q;}
 function placements(newPoint,earlier){const constraints=[],j=newPoint.l;
  for(const i of earlier){const s=sel[i],m=diff(s.v,newPoint.v),rows=tile(i,j,m,s.p,newPoint.p);if(!rows.length)return[];constraints.push([S[i],rows]);}
  constraints.sort((a,b)=>a[1].length-b[1].length);const ans=[],h=new Int8Array(n).fill(-1);
  function f(level){if(level===constraints.length){ans.push(Array.from(h,(v,k)=>v<0&&L.M[k][j]?0:v));return;}
   const [base,rows]=constraints[level];for(const z of rows){let accept=true;for(let k=0;k<z.length;k++){const r=z[k][0],v=(base[r]+z[k][1])%11;if(h[r]>=0&&h[r]!==v){accept=false;break;}}if(!accept)continue;let undo=0;for(let k=0;k<z.length;k++){const [r,d]=z[k];if(h[r]<0){undo|=1<<r;h[r]=(base[r]+d)%11;}}f(level+1);while(undo){const bit=undo&-undo;h[31-Math.clz32(bit)]=-1;undo^=bit;}}}f(0);return ans;}
 function visit(earlier,pools){if(hit||stopped)return;stats.partialCharts++;
   if(!pools.length){const full=sel.map((q,l)=>q),rs=Array.from({length:T.length},(_,k)=>full.map((q,l)=>11*l+q.v[k]));for(let r=0;r<n;r++){const q=[];for(let l=0;l<6;l++)for(const v of V[l][sel[l].p][r])q.push(11*l+(v+S[l][r])%11);rs.push(q);}verifyDirectionTable(rs);hit={sel:sel.slice(),shifts:S.slice(),blocks:rs};return;}
   const [pool,...more]=pools;for(const x of pool){if(++stats.attempts>limit){stopped=true;return;}const opts=placements(x,earlier);if(!opts.length){stats.dead++;continue;}stats.partialProfiles++;const next=more.map(dom=>dom.filter(y=>{const h=L.table[x.l][y.l].get(diff(x.v,y.v));return h&&(h[x.p]>>y.p&1);}));if(next.some(q=>!q.length))continue;next.sort((u,v)=>u.length-v.length);sel[x.l]=x;for(const shifts of opts){S[x.l]=shifts;visit([...earlier,x.l],next);if(hit||stopped)return;}sel[x.l]=null;S[x.l]=null;}}
 const pools=rem.map(j=>{const q=[];for(const v of seq){const r=L.table[first][j].get(mask(v)),s=L.table[second][j].get(diff(T,v));if(r&&s)for(let k=r[a]&s[b];k;k&=k-1)q.push({l:j,p:31-Math.clz32(k&-k),v});}return q;}).sort((p,q)=>p.length-q.length);
 for(const shifts of placements(sel[second],[first])){S[second]=shifts;visit([first,second],pools);if(hit||stopped)break;}return{stats,stopped,hit};
}
export {placeKFast};
