'use strict';
function closedDouble(words){
 const n=15,T=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)T.push(1<<i|1<<j|1<<k);
 const pc=new Uint8Array(1<<n);for(let i=1;i<pc.length;i++)pc[i]=pc[i>>1]+(i&1);
 let flags=0,accepted=0,least=100,samples=[];
 for(let ord=0;ord<words.length;ord++){const K=T.filter((_,i)=>words[ord][i]==='1');if(K.length!==275)throw Error('input');
 const link=Array.from({length:n},()=>new Uint16Array(n));for(let m of K){for(let xx=m;xx;xx&=xx-1){let a=xx&-xx,rest=m^a,b=rest&-rest,c=rest^b;link[31-Math.clz32(a)][31-Math.clz32(b)]|=c;link[31-Math.clz32(a)][31-Math.clz32(c)]|=b;}}
 for(let z=0;z<n;z++)for(let D=0;D<32768;D++)if(!(D&1<<z)&&pc[D]===8){flags++;let Y=32767^D^1<<z,ob=0;for(let ii=D;ii;ii&=ii-1){const a=ii&-ii,i=31-Math.clz32(a);for(let jj=(ii^a)&link[z][i];jj;jj&=jj-1){const j=31-Math.clz32(jj&-jj);if(link[i][j]&Y)ob++;}}
 least=Math.min(least,ob);if(!ob){accepted++;if(samples.length<10)samples.push([ord,z,D]);}}
 }return {parents:words.length,flags,accepted,least,samples};
}
const fs=require('node:fs'),path=require('node:path');const words=fs.readFileSync(path.join(__dirname,'ordinary275.txt'),'utf8').trim().split(/\s+/);const report=closedDouble(words);if(report.flags!==360360||report.accepted!==162)throw Error('closure');
function scanRegular(words,rows,run=false){
 let T=[],pc=new Uint8Array(32768);for(let i=0;i<15;i++)for(let j=i+1;j<15;j++)for(let k=j+1;k<15;k++)T.push(1<<i|1<<j|1<<k);for(let i=1;i<32768;i++)pc[i]=pc[i>>1]+(i&1);
 const grouped=new Map;for(const row of rows){const [q,d,f,h,B,U,V,a,z]=row;if(B!==2||a!==22||V!==275)continue;const k=q+':'+f;grouped.set(k,Math.max(h,grouped.get(k)??0));}
 let geom=0,sizes={},nodes=0,candidates=0,scored=0,solutions=0,loose=0,prototype=null,stageHist={},flags=0,phys=[];
 for(let ord=0;ord<words.length;ord++){const G=T.filter((_,i)=>words[ord][i]==='1'),F=new Set(G),links=Array.from({length:15},()=>new Uint16Array(15));for(const m of G)for(let xx=m;xx;xx&=xx-1){const a=xx&-xx,b=(m^a)&-(m^a),c=m^a^b;links[31-Math.clz32(a)][31-Math.clz32(b)]|=c;links[31-Math.clz32(a)][31-Math.clz32(c)]|=b;}
 for(let v=0;v<15;v++){const ov=1<<v,W=32767^ov;for(let D=W;D;D=(D-1)&W){if(pc[D]!==8)continue;const Y=W^D,forced=[],spare=[],cross=[];let valid=true,nYY=0,nDD=0;
 for(let i=0;i<15&&valid;i++)if(i!==v)for(let j=i+1;j<15;j++)if(j!==v){const t=1<<i|1<<j;if((t&D)&&(t&Y)){cross.push(t);continue;}
 const L=links[i][j];if((t&D)===t){if(L&ov){if(L&Y){valid=false;break;}forced.push(t);}else if(!(L&Y)){spare.push(t);nDD++;}}else if(!(L&D)){spare.push(t);nYY++;}}
 if(!valid)continue;geom++;const key=[forced.length,nDD,nYY].join(',');sizes[key]=(sizes[key]||0)+1;
 if(!run)continue;
 for(const [qf,h] of grouped){const [q,f]=qf.split(':').map(Number),need=q-275-48-f-forced.length;if(need<0||need>spare.length||forced.length>h)continue;
 for(let X=Y;X;X=(X-1)&Y)if(pc[X]===f){const avail=spare.filter(m=>!((m&X)===m&&F.has(m|ov)));if(avail.length<need)continue;
 const selected=cross.concat(forced);for(let i=X;i;i&=i-1)selected.push(ov|i&-i);
 function chooseEdges(at,left,nD){nodes++;if(!left){const L=new Set(selected);for(const t of G){if([...bitsOf(t)].every(b=>L.has(t^b)))return;}candidates++;const K=G.concat(selected.map(p=>p|32768));const relevant=[];let s=twoOutScreen(K,15,v,481,false,x=>{let map=x.B.reduce((y,z,i)=>y+z*4**i,0);relevant.push([ord,15,v,map,x.score]);});if(!s.feasible)return;
 flags++;for(const r of relevant){scored++;if(r[4]!==481){loose++;continue;}const z=colorLayout(K,r,481);stageHist[z.stage]=(stageHist[z.stage]||0)+1;if(z.sat){solutions++;if(!prototype)prototype=z.witness;}}return;}
 for(let i=at;i+left<=avail.length;i++){const e=avail[i],d=+(!!(e&D));if(nD+d>h)continue;selected.push(e);chooseEdges(i+1,left-1,nD+d);selected.pop();}}
 chooseEdges(0,need,forced.length);
 }} }}}
 function* bitsOf(t){for(let b=t;b;b&=b-1)yield b&-b;}
 return {geom,sizes,nodes,candidates,flags,scored,loose,solutions,stageHist,prototype};
}
const classes=scanRegular(words,[],false);if(classes.geom!==162||classes.sizes['6,0,0']!==162||Object.keys(classes.sizes).length!==1)throw Error('forced holes');console.log(JSON.stringify({parents:8,flags:report.flags,closed:162,allHaveSixForcedHoles:true}));
