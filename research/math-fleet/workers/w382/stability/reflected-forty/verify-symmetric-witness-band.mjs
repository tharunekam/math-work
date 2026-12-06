import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
const data=JSON.parse(readFileSync(new URL("./symmetric-witness-band.json",import.meta.url),"utf8"));
const W=data.witness;
const physical=[];
for(let d=1;3*d<=89;d++)for(let a=1;a+3*d<=90;a++)physical.push([a,a+d,a+2*d,a+3*d]);
assert.equal(physical.length,1305);
const free=s=>physical.every(e=>!e.every(x=>s.includes(x)));
const order=sets=>sets.map(s=>s.join(",")).sort();
assert.equal(W.length,40);assert(free(W));
for(const s of data.forties){assert.equal(s.length,40);assert(free(s));assert.equal(s.filter(x=>W.includes(x)).length,32);}
assert.deepEqual(order([data.forties[0].map(x=>91-x).sort((a,b)=>a-b)]),order([data.forties[1]]));
for(const x of W)for(let y=1;y<=90;y++)if(!W.includes(y))assert(!free(W.filter(t=>t!==x).concat(y)));
function twoFinal(W,r,firstRange){
 const other=Array.from({length:90},(_,i)=>i+1).filter(x=>!W.includes(x)), wi=new Map(W.map((x,i)=>[x,i])),oi=new Map(other.map((x,i)=>[x,i]));
 const B=W.map((_,i)=>1n<<BigInt(i)), index=new Map(B.map((b,i)=>[b,i])),local=other.map(()=>[]),touch=other.map(()=>new Uint32Array(40));
 const incident=W.map(()=>[]),owner=[],bit=[],rows=other.map(()=>[]);
 for(let d=1;3*d<=89;d++)for(let a=1;a+3*d<=90;a++){
   const edge=[a,a+d,a+2*d,a+3*d],outs=edge.filter(x=>oi.has(x));if(!outs.length)throw Error('Witness progression');
   if(outs.length===1){const p=oi.get(outs[0]),m=1<<local[p].length,id=owner.length;
     if(m<=0)throw Error('Local mask range');
     owner.push(p);bit.push(m);const inds=edge.filter(x=>wi.has(x)).map(x=>wi.get(x));local[p].push(inds.reduce((v,i)=>v|B[i],0n));
     for(const i of inds){touch[p][i]|=m;incident[i].push(id);}
   }else for(const x of outs)rows[oi.get(x)].push(...edge.filter(y=>y!==x));
 }
 const ids=new Map([['|',0]]),patterns=[{one:[],pos:[],neg:[]}],table=[];
 const pair=(i,j)=>i<j?40*i+j:40*j+i;
 function indices(m){const u=[];for(;m;m&=m-1n)u.push(index.get(m&-m));return u;}
 for(const ar of local){
   const tab=new Uint16Array(1<<ar.length);table.push(tab);
   for(let mask=1;mask<tab.length;mask++){
     const kept=[];for(let m=mask;m;m&=m-1)kept.push(ar[31-Math.clz32(m&-m)]);
     const common=kept.reduce((a,b)=>a&b),one=indices(common),two=new Set;
     for(const u of indices(kept[0]&~common)){
       let rest=null;for(const e of kept)if(!(B[u]&e))rest=rest===null?e:rest&e;
       if(rest===null)throw Error('Inconsistent singleton');
       for(const v of indices(rest&~common))if(u!==v)two.add(pair(u,v));
     }
     const pos=[...two].sort((a,b)=>a-b),neg=[];
     for(let i=0;i<one.length;i++)for(let j=i+1;j<one.length;j++)neg.push(pair(one[i],one[j]));
     const key=one.join(',')+'|'+pos.join(',');let id=ids.get(key);
     if(id===undefined){id=patterns.length;if(id>=65536)throw Error('Profile overflow');ids.set(key,id);patterns.push({one,pos,neg});}
     tab[mask]=id;
   }
 }
 const single=new Int16Array(40),twos=new Int16Array(1600),blocked=new Uint32Array(50),coverage=new Uint8Array(owner.length),present=new Uint8Array(91);
 const changed=new Uint8Array(50),old=new Uint32Array(50),touched=new Uint8Array(50);
 let active=0,parents=0,pairs=0,eligible=0,above=0,checks=0;
 const hits=[];
 function apply(id,dir){const v=patterns[id];for(const j of v.one)single[j]+=dir;for(const k of v.pos)twos[k]+=dir;for(const k of v.neg)twos[k]-=dir;}
 for(let p=0;p<50;p++){blocked[p]=table[p].length-1;if(!blocked[p])active++;apply(table[p][blocked[p]],1);}
 for(const x of W)present[x]=1;
 function flip(i,sgn){
   present[W[i]]=sgn===1?0:1;
   let n=0;const ar=incident[i];
   for(let t=0;t<ar.length;t++){const id=ar[t],ch=sgn===1?coverage[id]++===0:--coverage[id]===0;
     if(!ch)continue;const p=owner[id];if(!changed[p]){changed[p]=1;old[p]=blocked[p];touched[n++]=p;}blocked[p]^=bit[id];
   }
   for(let j=0;j<n;j++){const p=touched[j],prev=old[p],cur=blocked[p];changed[p]=0;
     if(!prev)active--;if(!cur)active++;
     const a=table[p][prev],b=table[p][cur];if(a!==b){if(a)apply(a,-1);if(b)apply(b,1);}
   }
 }
 function add(opts,k,start){
   checks++;if(!k){hits.push(Array.from({length:90},(_,i)=>i+1).filter(x=>present[x]));return;}
   for(let j=start;j<=opts.length-k;j++){const p=opts[j],es=rows[p];let good=true;for(let n=0;n<es.length;n+=3)if(present[es[n]]&&present[es[n+1]]&&present[es[n+2]]){good=false;break;}
     if(good){present[other[p]]=1;add(opts,k-1,j+1);present[other[p]]=0;}
   }
 }
 function visit(d,start){
   if(d===r-2){parents++;for(let i=start;i<39;i++){const sub=active+single[i],base=40*i;for(let j=i+1;j<40;j++){
     pairs++;const n=sub+single[j]+twos[base+j];if(n<r)continue;
     eligible++;if(n>r)above++;const opts=[];
     for(let p=0;p<50;p++)if(!(blocked[p]&~(touch[p][i]|touch[p][j])))opts.push(p);
     if(opts.length!==n)throw Error('Two-deletion count');
     present[W[i]]=present[W[j]]=0;add(opts,r,0);if(n>r)add(opts,r+1,0);present[W[i]]=present[W[j]]=1;
   }}return;}
   for(let i=start;i<=40-(r-d);i++){flip(i,1);visit(d+1,i+1);flip(i,-1);}
 }
 if(r===2){visit(0,0);}else for(let i=firstRange[0];i<firstRange[1]&&i<=40-r;i++){flip(i,1);visit(1,i+1);flip(i,-1);}
 return {r,firstRange,parents,pairs,eligible,above,checks,hits};
}
function exactComplementSide(W,target){
 const Wset=new Set(W),C=Array.from({length:90},(_,i)=>i+1).filter(x=>!Wset.has(x)),ix=new Map(C.map((x,i)=>[x,i]));
 const bits=C.map((_,i)=>1n<<BigInt(i)),idx=new Map(bits.map((b,i)=>[b,i])),full=(1n<<50n)-1n;
 const edges=[],widx=new Map(W.map((x,i)=>[x,i])),single=W.map(()=>[]),multi=W.map(()=>[]);
 for(let a=1;a<=90;a++)for(let d=1;a+3*d<=90;d++){
   const r=[a,a+d,a+2*d,a+3*d],ws=r.filter(x=>Wset.has(x));
   if(ws.length===0)edges.push(r.reduce((s,x)=>s|bits[ix.get(x)],0n));
   if(ws.length===1)single[widx.get(ws[0])].push(r.filter(x=>ix.has(x)).reduce((s,x)=>s|bits[ix.get(x)],0n));
   if(ws.length>=2)for(const p of ws)multi[widx.get(p)].push(...r.filter(x=>x!==p));
 }
 const visit=new Uint8Array(91),need=41-target;
 let searchNodes=0,sets=0,eligible=0,completionNodes=0,maxEligible=0;
 const histogram=new Array(41).fill(0),found=[];
 function complete(opts,start,k){
   completionNodes++;
   if(k===0){found.push(Array.from({length:90},(_,i)=>i+1).filter(x=>visit[x]));return;}
   for(let a=start;a<=opts.length-k;a++){
     const i=opts[a],v=multi[i];let yes=true;
     for(let j=0;j<v.length;j+=3)if(visit[v[j]]&&visit[v[j+1]]&&visit[v[j+2]]){yes=false;break;}
     if(yes){visit[W[i]]=1;complete(opts,a+1,k-1);visit[W[i]]=0;}
   }
 }
 function emit(deleted){
   sets++;const opts=[];
   for(let i=0;i<W.length;i++)if(single[i].every(e=>!!(e&deleted)))opts.push(i);
   maxEligible=Math.max(maxEligible,opts.length);histogram[opts.length]++;
   if(opts.length<need)return;
   eligible++;for(let i=0;i<C.length;i++)visit[C[i]]=Number(!(bits[i]&deleted));
   complete(opts,0,need);
 }
 function augment(mask,n,deleted){
   if(n===0){emit(deleted);return;}
   while(mask){const b=mask&-mask;mask^=b;augment(mask,n-1,deleted|b);}
 }
 function cover(rows,budget,deleted,mustKeep){
   searchNodes++;
   if(!rows.length){augment(full&~(deleted|mustKeep),budget,deleted);return;}
   if(!budget||rows.includes(0n))return;
   let used=0n,count=0;const degree=new Uint16Array(50);
   for(const e of rows){
     if(!(e&used)){used|=e;if(++count>budget)return;}
     for(let v=e;v;v&=v-1n)degree[idx.get(v&-v)]++;
   }
   let best=0;for(let i=1;i<50;i++)if(degree[i]>degree[best])best=i;
   const b=bits[best];
   cover(rows.filter(e=>!(e&b)),budget-1,deleted|b,mustKeep);
   cover(rows.map(e=>e&~b),budget,deleted,mustKeep|b);
 }
 cover(edges,50-target,0n,0n);
 return {target,insideNeeded:need,searchNodes,complementSets:sets,maxEligible,eligible,completionNodes,
   histogram:histogram.slice(0,maxEligible+1),solutions:found};
}
for(let r=2;r<=9;r++){
 const v=twoFinal(W,r,[0,40]);
 assert.equal(v.eligible,data.neighborCount[r-1]);
 assert.deepEqual(order(v.hits.filter(s=>s.length===40)),order(r===8?data.forties:[]));
 assert.deepEqual(v.hits.filter(s=>s.length===41),data.fortyOnes);
 console.log({removed:r,masks:v.pairs,eligible:v.eligible,solutions:v.hits.length});
}
for(const shard of data.tenDeletionShards){
 assert.deepEqual(twoFinal(W,10,shard.firstRange),shard);
 assert.equal(shard.hits.length,0);
 console.log({removed:10,firstRange:shard.firstRange,masks:shard.pairs});
}
for(const record of data.complement){
 assert.deepEqual(exactComplementSide(W,record.target),record);
 assert.equal(record.solutions.length,0);
 console.log({outside:record.target,sets:record.complementSets,eligible:record.eligible});
}
