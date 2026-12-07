import assert from 'node:assert/strict';
function frobenius55(){
 const S=55,p=11,scale=[1,3,9,5,4],idx=(r,x)=>11*r+(x%11+11)%11,gs=[];for(let a=0;a<5;a++)for(let b=0;b<11;b++)gs.push(Array.from({length:66},(_,v)=>v>=S?S+(scale[a]*(v-S)+b)%11:idx((Math.floor(v/11)+a)%5,scale[a]*(v%11)+b)));
 const pid=Array.from({length:66},()=>new Int8Array(66).fill(-1)),orb=[];for(let i=0;i<66;i++)for(let j=0;j<i;j++)if(pid[i][j]===-1){const a=[];for(const g of gs){const x=g[i],y=g[j];if(pid[x][y]!==-1)throw Error('nonfree pair');pid[x][y]=pid[y][x]=orb.length;a.push([x,y]);}orb.push(a);}if(orb.length!==39)throw Error('39');
 function pairs(row){const P=[];for(let i=0;i<row.length;i++)for(let j=0;j<i;j++)P.push(pid[row[i]][row[j]]);return P;}
 const short=Array.from({length:11},(_,x)=>{const line=[55,...scale.map((s,i)=>idx(i,s*x))],freq=new Map;for(const e of pairs(line))freq.set(e,(freq.get(e)??0)+1);if(freq.size!==3||[...freq.values()].some(n=>n!==5))throw Error('short');return{line,ids:[...freq.keys()]};});
 return{gs,pid:pid.map(a=>[...a]),short};
}
function frameReps(T){const seen=new Set(),reps=[];for(const t of T){if(seen.has(t.join(',')))continue;const orbit=new Set();for(let u=1;u<11;u++)for(let s=0;s<11;s++)orbit.add(t.map(x=>(u*x+s)%11).sort((a,b)=>a-b).join(','));for(const k of orbit)seen.add(k);reps.push({t,size:orbit.size});}return reps;}
function solveF55(w,frame){
 const used=new Set(frame.flatMap(i=>w.short[i].ids)),rem=Array.from({length:39},(_,i)=>i).filter(i=>!used.has(i));const pm=w.pid.map(r=>r.map(y=>{const i=rem.indexOf(y);return i<0?0:1<<i;})),top=(1<<30)-1;
 const A=new Map,stats={normalFrames:frame,anchorRepresentatives:0,anchorMaskCount:0,outsideBasedBlocks:0,outsideOrbits:0,completeOrbits:0};const witness=[];
 function grow(row,k,start,mask,callback){if(row.length===k){callback(row,mask);return;}for(let i=start;i<=55-(k-row.length);i++){let h=mask,ok=true;for(const j of row){const v=pm[i][j];if(!v||(h&v)){ok=false;break;}h|=v;}if(ok){row.push(i);grow(row,k,i+1,h,callback);row.pop();}}}
 grow([55,56],6,0,pm[55][56],(r,m)=>{stats.anchorRepresentatives++;if(!A.has(m))A.set(m,[]);A.get(m).push(r.slice());});
 stats.anchorMaskCount=A.size;
 grow([0],6,1,0,(r,m)=>{stats.outsideBasedBlocks++;const z=A.get(top^m);if(!z)return;const images=w.gs.map(g=>r.map(x=>g[x]).sort((a,b)=>a-b)).filter(y=>y[0]===0);if(images.some(y=>{for(let i=1;i<6;i++)if(y[i]!==r[i])return y[i]<r[i];return false;}))return;stats.completeOrbits+=z.length;for(const a of z)witness.push({frame:frame.map(i=>w.short[i].line),long:[a,r.slice()]});});
 if(stats.outsideBasedBlocks%6)throw Error('nonfree orbit');stats.outsideOrbits=stats.outsideBasedBlocks/6;
 return {stats,witness};
}
const w=frobenius55(),triples=[];
for(let i=0;i<11;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){const r=[k,j,i];assert.equal(new Set(r.flatMap(h=>w.short[h].ids)).size,9);triples.push(r);}
const rep=frameReps(triples);assert.deepEqual(rep,[{t:[0,1,2],size:55},{t:[0,1,3],size:110}]);
const result=rep.map(r=>solveF55(w,r.t));
const expected=[{"normalFrames":[0,1,2],"anchorRepresentatives":7,"anchorMaskCount":7,"outsideBasedBlocks":102,"outsideOrbits":17,"completeOrbits":0},{"normalFrames":[0,1,3],"anchorRepresentatives":2,"anchorMaskCount":2,"outsideBasedBlocks":66,"outsideOrbits":11,"completeOrbits":0}];
assert.deepEqual(result.map(x=>x.stats),expected);assert(result.every(z=>!z.witness.length));
console.log(JSON.stringify(expected));
