function wallOrderFilter(S,L,B){const wm=L.flatMap(k=>[k,k+1]),hm=L.flatMap(k=>[k+1,k]),corner=new Map(),ord=[];
 for(let id=0;id<B.length;id++){const cs=B[id].slice();function visit(k){if(k<cs.length){for(let j=k;j<cs.length;j++){[cs[k],cs[j]]=[cs[j],cs[k]];visit(k+1);[cs[k],cs[j]]=[cs[j],cs[k]];}return;}
 let x=0;const segments=cs.map(c=>{const s={c:c^1,x,w:hm[c],h:wm[c]};x+=s.w;return s;});if(x!==S)throw Error('perpendicular edge extent');
 const q=ord.length;ord.push({id,segments});const key=segments[0].c;if(!corner.has(key))corner.set(key,[]);corner.get(key).push(q);}visit(0);}
 const all=new Map(),max=L.at(-1)+1;function keep(previous,code,x,y){if(!previous.length)return previous;const k=code>>1,w=wm[code],h=hm[code];let filterCode=code+','+x+','+y;
 // All labels are distinct. An interior placement excludes an edge occurrence of that same label, even when the rectangles would be physically disjoint.
 let mask=all.get(filterCode);if(!mask){mask=new Int8Array(ord.length);if(all.size>=120)all.clear();all.set(filterCode,mask);}
 const valid=[];for(const id of previous){if(!mask[id]){const layout=ord[id];let accept=true;for(const r of layout.segments){if((r.c>>1)===k){if(r.c!==code||r.x!==x||y!==0){accept=false;break;}continue;}
 if(y<r.h&&x<r.x+r.w&&r.x<x+w){accept=false;break;}}mask[id]=accept?1:-1;}if(mask[id]>0)valid.push(id);}return valid;}
 return{initial:c=>corner.get(c)||[],keep};}
function physicalSweep(S,L,B,orderedFilter=null) {
 const n=L.length,m=B.length,blocks=Math.ceil(m/32),members=L.map(()=>new Uint32Array(blocks)),long=L.map(()=>new Uint32Array(blocks)),all=new Uint32Array(blocks).fill(0xffffffff);
 if(m%32)all[blocks-1]=2**(m%32)-1;
 const bit=L.map((k,i)=>1n<<BigInt(i)),wm=L.flatMap(k=>[k,k+1]),hm=L.flatMap(k=>[k+1,k]),full=(1n<<BigInt(n))-1n;
 for(let j=0;j<m;j++)for(const c of B[j]){const i=c>>1,p=j>>5,v=1<<(j%32);members[i][p]|=v;if(c%2)long[i][p]|=v;}
 const reference=B.map(root=>root.reduce((s,c)=>s|bit[c>>1],0n)),complements=B.map((root,j)=>{const z=new Uint32Array(blocks);for(let a=0;a<m;a++)if(!(reference[j]&reference[a]))z[a>>5]|=1<<(a%32);return z;});
 function setMember(s,code,onWall,axisChanged){const i=code>>1,a=members[i],b=long[i],out=new Uint32Array(blocks);let any=0;
  for(let j=0;j<blocks;j++){const accept=onWall?((code%2===Number(!axisChanged))?b[j]:a[j]&~b[j]):~a[j];out[j]=s[j]&accept;any|=out[j];}return any?out:null;}
 function both(a,b){for(let j=0;j<blocks;j++){let v=a[j];while(v){const z=v&-v;v^=z;const p=complements[(j<<5)+31-Math.clz32(z)];for(let i=0;i<blocks;i++)if(p[i]&b[i])return true;}}return false;}
 const reaches=new Map();function canFill(r,d,space){if(d===0)return true;const key=r.toString(36)+','+Math.min(space,L[n-1]+1);
 let z=reaches.get(key);if(z===undefined){z=1n;for(let i=0;i<n;i++)if(r&bit[i]){const a=z;if(L[i]<=space)z|=a<<BigInt(L[i]+1);if(L[i]+1<=space)z|=a<<BigInt(L[i]);}if(reaches.size>16000)reaches.clear();reaches.set(key,z);}return Boolean(z>>BigInt(d)&1n);}
 function solve(j,ordered,cap,guide=null){const q={nodes:0,perimeter:0,height:0,late:0,limit:false,answer:null};if(ordered.slice().sort((a,b)=>a-b).join()!=B[j].slice().sort((a,b)=>a-b).join())throw Error('foreign first wall');let z=0,rem=full;
 const trace=[],profile=[],pred=(x,y,c)=>!guide||guide.has([x,y,c].join(','));
 let bot=all,top=all,right=complements[j],orderedBottom=orderedFilter?.initial(ordered[0]),orderedTop=orderedFilter?.initial(ordered.at(-1));for(const c of ordered){const k=c>>1,h=hm[c];if(!pred(0,z,c))return q;if(orderedFilter){orderedBottom=orderedFilter.keep(orderedBottom,c,0,z);orderedTop=orderedFilter.keep(orderedTop,c,0,S-z-h);if(!orderedBottom.length||!orderedTop.length)return q;}trace.push([L[k],0,z,wm[c],h]);profile.push([0,z,z+h,c,wm[c]]);bot=setMember(bot,c,z===0,true);top=setMember(top,c,z+h===S,true);right=setMember(right,c,wm[c]===S,false);if(!bot||!top||!right)return q;rem^=bit[k];z+=h;}
 if(z!==S||!both(bot,top))return q;
 function step(segments,rest,b,t,a,orderedB,orderedT){if(q.answer||q.limit)return;if(q.nodes>=cap){q.limit=true;return;}q.nodes++;
  let x=S;for(const row of segments)x=Math.min(x,row[4]);if(x===S){if(rest===0n)q.answer=trace.map(y=>y.slice());return;}
  let shortest=S+1;for(let i=0;i<n;i++)if(rest&bit[i]){shortest=Math.min(shortest,L[i]);if(x+L[i]>S){q.late++;return;}}
  const window=Math.min(x+shortest,S),events=new Set(segments.map(s=>s[4]).filter(p=>p<window));
  for(const p of events){let d=0;for(let i=0;i<=segments.length;i++){if(i<segments.length&&segments[i][4]===p){d+=segments[i][2]-segments[i][1];continue;}if(d&&!canFill(rest,d,S-p)){q.height++;return;}d=0;}}
  const next=[],holes=[];for(const s of segments){if(s[4]!==x){next.push(s);continue;}const last=holes.at(-1);if(last&&last[1]===s[1])last[1]=s[2];else holes.push([s[1],s[2]]);}
  function refill(hole,y,r,bottom,upper,target,obs,ots){if(q.limit||q.answer)return;if(hole===holes.length){if(!both(bottom,upper)){q.perimeter++;return;}step(next.slice().sort((s,v)=>s[1]-v[1]),r,bottom,upper,target,obs,ots);return;}
   const [begin,end]=holes[hole];if(y===end){refill(hole+1,holes[hole+1]?.[0],r,bottom,upper,target,obs,ots);return;}
   const d=end-y;if(!canFill(r,d,S-x))return;
   for(let i=0;i<n;i++){if(!(bit[i]&r))continue;for(const c of [2*i,2*i+1]){const w=wm[c],h=hm[c];if(h>d||x+w>S||!pred(x,y,c))continue;
    const rest=r^bit[i];if(h<d&&!canFill(rest,d-h,S-x))continue;
    const nb=setMember(bottom,c,y===0,true),nt=setMember(upper,c,y+h===S,true),nr=setMember(target,c,x+w===S,false);if(!nb||!nt||!nr){q.perimeter++;continue;}
    let nbounds=obs,ntops=ots;if(orderedFilter){nbounds=orderedFilter.keep(obs,c,x,y);if(!nbounds.length){q.perimeter++;continue;}ntops=orderedFilter.keep(ots,c,x,S-y-h);if(!ntops.length){q.perimeter++;continue;}}next.push([x,y,y+h,c,x+w]);trace.push([L[i],x,y,w,h]);refill(hole,y+h,rest,nb,nt,nr,nbounds,ntops);trace.pop();next.pop();if(q.limit||q.answer)return;
   }}
  }
  refill(0,holes[0][0],rest,b,t,a,orderedB,orderedT);
 }
 step(profile,rem,bot,top,right,orderedBottom,orderedTop);return q;
 }
 return{solve};
}
function orderedSweep(S,L,B,make,range,cap,selected=null){const solver=make(S,L,B),out={range,cap,orders:0,nodes:0,physicalEndRejections:0,perimeterRejections:0,lateRejections:0,limits:[],solutions:[]};
function one(i,ord){const r=solver.solve(i,ord,cap);out.orders++;out.nodes+=r.nodes;out.physicalEndRejections+=r.height;out.perimeterRejections+=r.perimeter;out.lateRejections+=r.late;if(r.limit)out.limits.push([i,ord.slice()]);if(r.answer)out.solutions.push([i,r.answer]);}
if(selected){for(const [i,order] of selected.slice(...range)){one(i,order);if(out.solutions.length)break;}return out;}
for(let i=range[0];i<range[1];i++){const a=B[i].slice();function perm(j){if(out.solutions.length)return;if(j===a.length){if(a[0]<a.at(-1))one(i,a);return;}for(let k=j;k<a.length;k++){[a[j],a[k]]=[a[k],a[j]];perm(j+1);[a[j],a[k]]=[a[k],a[j]];}}perm(0);if(out.solutions.length)break;}return out;}
function sweepControls(boards,make){const out=[];for(const t of boards){const S=Math.max(...t.map(r=>r[1]+r[3])),L=t.map(r=>r[0]).sort((a,b)=>a-b),B=[0,1,2,3].map(d=>t.filter(r=>[r[1]===0,r[1]+r[3]===S,r[2]===0,r[2]+r[4]===S][d]).sort((a,b)=>a[d<2?2:1]-b[d<2?2:1]).map(r=>2*L.indexOf(r[0])+Number(r[d<2?3:4]>r[0]))),g=make(S,L,B);
 const guide=new Set(t.map(r=>[r[1],r[2],2*L.indexOf(r[0])+Number(r[3]>r[0])].join(',')));let ok=g.solve(0,B[0],600,guide);if(!ok.answer)throw Error('physical '+JSON.stringify({S,ok}));out.push([S,L.length,ok.nodes,ok.answer.length]);const z=g.solve(0,B[0],50000);out.push([S,L.length,'unhinted',z.nodes,!!z.answer,z.limit]);if(!z.answer&&!z.limit)throw Error('positive branch incorrectly exhausted');}return out;}
export {physicalSweep,wallOrderFilter,orderedSweep,sweepControls};
