import fs from 'node:fs';
import {createHash} from 'node:crypto';
function distance(blocks,S,budget){
 const inS=new Set(S), outside=Array.from({length:66},(_,i)=>i+1).filter(x=>!inS.has(x)),owner=new Int16Array(67*67).fill(-1),type=[],ix=new Map(S.map((x,i)=>[x,i])),pk=new Int16Array(13*13),who=[];
 for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){pk[i*13+j]=pk[j*13+i]=who.length;who.push([S[i],S[j]]);}
 for(const [i,b] of blocks.entries()){type.push(b.filter(x=>inS.has(x)).length);for(let x=0;x<6;x++)for(let y=0;y<x;y++){let a=b[x],c=b[y];if(owner[a*67+c]>=0)throw Error('duplicate');owner[a*67+c]=owner[c*67+a]=i;}}
 const owners=who.map(([a,b])=>owner[a*67+b]);const at=who.map(()=>[]),cand=[],stamp=new Uint32Array(143);let n=0;const r=Array(6);
 for(let i=0;i<13;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){r[0]=S[i];r[1]=S[j];r[2]=S[k];const ps=[pk[i*13+j],pk[i*13+k],pk[j*13+k]];const orig=owners[ps[0]];const same=owners[ps[1]]===orig&&owners[ps[2]]===orig;
 for(let a=0;a<outside.length;a++){r[3]=outside[a];for(let b=0;b<a;b++){r[4]=outside[b];for(let c=0;c<b;c++){r[5]=outside[c];n++;if(same&&blocks[orig].includes(r[3])&&blocks[orig].includes(r[4])&&blocks[orig].includes(r[5]))continue;
 const loss=[]; for(let v=1;v<6&&loss.length<=budget;v++)for(let u=0;u<v;u++){const z=owner[r[u]*67+r[v]];if(type[z]!==2&&stamp[z]!==n){stamp[z]=n;loss.push(z);}}
 if(loss.length>budget)continue;const p=[];for(let v=1;v<6;v++)for(let u=0;u<v;u++)p.push(Math.min(r[v],r[u])*67+Math.max(r[v],r[u]));const id=cand.length;cand.push({loss,keys:p,ps,points:r.slice()});for(const k of ps)at[k].push(id);
 }}}}
 const drop=new Uint8Array(143),covered=new Uint8Array(78),physical=new Uint8Array(67*67);let nodes=0,path=[],win=null,hist={},maxNew=0;
 function ok(t,spent){if(t.ps.some(x=>covered[x])||t.keys.some(x=>physical[x]))return false;let c=spent;for(const i of t.loss)if(!drop[i]&&++c>budget)return false;return true;}
 function dfs(spent){nodes++;let pool=null;for(let k=0;k<78;k++){if(covered[k]||type[owners[k]]===3&&!drop[owners[k]])continue;const available=at[k].filter(id=>ok(cand[id],spent));if(!available.length)return false;if(!pool||available.length<pool.length)pool=available;}
 if(!pool){hist[path.length]=(hist[path.length]||0)+1; if(path.length<maxNew)return false;maxNew=path.length;win={additional_omissions:spent,deleted:blocks.map((_,i)=>i).filter(i=>drop[i]||type[i]===2),added:path.map(i=>cand[i].points)};return false;}
 for(const id of pool){const t=cand[id],delta=t.loss.filter(i=>!drop[i]);for(const i of delta)drop[i]=1;for(const i of t.ps)covered[i]=1;for(const i of t.keys)physical[i]=1;path.push(id);if(dfs(spent+delta.length))return true;path.pop();for(const i of delta)drop[i]=0;for(const i of t.ps)covered[i]=0;for(const i of t.keys)physical[i]=0;}return false;
 }
 dfs(0);const feasible=!!win;return {solution_histogram:hist,maximum_new_secants:maxNew,budget,physical_six_rows_examined:n,eligible_nonoriginal_secants:cand.length,states:nodes,feasible,witness:win};
}
const table = fs.readFileSync(process.argv[2]);
if (createHash('sha256').update(table).digest('hex') !== 'b2c8bcac6cef94ba54512f70d97df37ecea0f6b63429c5afec013616a24ddeb9') throw Error('source table digest');
const rows=table.toString().trim().split(/\n/).map(r=>r.trim().split(/\s+/).map(Number));
const S=[1,17,26,27,28,35,40,46,48,52,54,56,59];
for(const d of [2,3]) for(const budget of [6,7]) console.log(d, JSON.stringify(distance(rows.slice((d-1)*143,d*143), S, budget)));
