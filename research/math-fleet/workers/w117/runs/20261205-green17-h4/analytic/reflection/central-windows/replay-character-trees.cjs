'use strict';
const crypto=require('node:crypto'),fs=require('node:fs');
const {parityGroup}=require('./build-character.cjs'),{groupFormula}=require('./build-groups.cjs');
function geoGroup(ps,chosen,earlier){const picked=new Set(ps),label=x=>139<=x&&x<278&&picked.has(277-x)?277-x:x;const fixedRed=new Set([278,chosen]),fixedBlue=new Set(earlier),n=278,bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),index=new Map(bit.map((v,i)=>[v,i])),single=bit.map(()=>0n),pair=bit.map(()=>bit.map(()=>0n)),positive=[],seen=new Set();let blocked=0n,initialConflict=false;
 for(let d=1;2*d<279;d++)for(let a=0;a+2*d<279;a++){const row=[...new Set([label(a),label(a+d),label(a+2*d)])];if(row.some(x=>fixedBlue.has(x)))continue;const v=row.filter(x=>!fixedRed.has(x));if(v.length===0)initialConflict=true;else if(v.length===1)blocked|=bit[v[0]];else if(v.length===2){single[v[0]]|=bit[v[1]];single[v[1]]|=bit[v[0]]}else for(let i=0;i<3;i++){let x=v[i],y=v[(i+1)%3],z=v[(i+2)%3];pair[x][y]|=bit[z];pair[y][x]|=bit[z]}}
 for(let d=1;16*d<279;d++)for(let a=0;a+16*d<279;a++){let p=0n,hit=false;for(let j=0;j<17;j++){const x=label(a+j*d);if(fixedRed.has(x)){hit=true;break}if(!fixedBlue.has(x))p|=bit[x]}if(!hit&&!seen.has(p)){seen.add(p);positive.push(p)}}
 return {bit,index,single,pair,positive,blocked,initialConflict}}

function treeGeo(data,cap){const {bit,index,single,pair,positive,blocked,initialConflict}=data,words=new Int16Array(cap);let cursor=0,leaves=0,depth=0;let rss=[];if(initialConflict)return{words:[-32768],count:1,leaves:1,depth:0};
 function visit(rs,off,open){depth=Math.max(depth,rs.length);if(cursor>=cap)throw Error('tree bound '+cap);let best=18,id=-1,options=0n;for(const i of open){let v=positive[i]&~off,q=v,k=0;while(q&&k<best){k++;q&=q-1n}if(k<best){best=k;id=i;options=v;if(!k)break}}if(id<0)throw Error('true model '+rs.join(','));words[cursor++]=best?id:-1-id;if(!best){leaves++;return}while(options){const b=options&-options,i=index.get(b);options-=b;let next=off|single[i];for(const r of rs)next|=pair[i][r];visit([...rs,i],next,open.filter(j=>(b&positive[j])===0n));off|=b}}
 visit([],blocked,positive.map((_,i)=>i));return{words:words.subarray(0,cursor),count:cursor,leaves,depth}}

function replayGroup(ps,chosen,earlier,words){const shared=new Set(ps),n=278,key=x=>x<139||x>=278||!shared.has(277-x)?x:277-x,offBase=new Set(earlier),inBase=new Set([278,chosen]),members=Array.from({length:n},()=>[]),physicalRed=[],bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),ix=new Map(bit.map((v,j)=>[v,j]));for(let x=0;x<279;x++){const i=key(x);if(inBase.has(i))physicalRed.push(x);else if(!offBase.has(i))members[i].push(x)}
 const triple=rs=>{for(const x of rs)for(const y of rs)if(x<y&&rs.includes(2*y-x))return true;return false};if(triple(physicalRed)){if(words.length!==1||words[0]!==-32768)throw Error('bad initial proof');return{count:1,leaves:1,depth:0}}
 const p=[],seen=new Set();for(let d=1;16*d<279;d++)for(let a=0;a+16*d<279;a++){let mask=0n,sat=false;for(let j=0;j<17;j++){const x=a+j*d;if(physicalRed.includes(x)){sat=true;break}const i=key(x);if(!offBase.has(i))mask|=bit[i]}if(!sat&&!seen.has(mask)){p.push(mask);seen.add(mask)}}
 const u=bit.map(()=>0n),v=bit.map(()=>bit.map(()=>0n)),alive=members.map((xs,i)=>xs.length?i:-1).filter(i=>i>=0);let blocked=0n;for(const i of alive)if(triple([...physicalRed,...members[i]]))blocked|=bit[i];for(const i of alive)for(const j of alive){if(i>=j)continue;if(triple([...physicalRed,...members[i],...members[j]])){u[i]|=bit[j];u[j]|=bit[i]}for(const x of members[i])for(const y of members[j])for(const z of [2*x-y,2*y-x,...((x+y)%2===0?[(x+y)/2]:[])])if(z>=0&&z<278&&!offBase.has(key(z))&&!inBase.has(key(z)))v[i][j]|=bit[key(z)];v[j][i]=v[i][j]}
 let cur=0,leaves=0,depth=0;function walk(selected,blocked){depth=Math.max(depth,selected.length);if(cur>=words.length)throw Error('truncated evidence');const tag=words[cur++],r=p[tag<0?-1-tag:tag];if(r===undefined||selected.some(i=>(r&bit[i])!==0n))throw Error('bad chosen AP');let opts=r&~blocked;if((tag<0)!==(opts===0n))throw Error('bad terminal');if(!opts){leaves++;return}while(opts){const b=opts&-opts,i=ix.get(b);opts-=b;let next=blocked|u[i];for(const j of selected)next|=v[i][j];walk([...selected,i],next);blocked|=b}}
 walk([],blocked);if(cur!==words.length)throw Error('trailing evidence');return{count:cur,leaves,depth}}

function geometric(p,site,earlier,cap){const geom=geoGroup(p,site,earlier),tree=treeGeo(geom,cap),check=replayGroup(p,site,earlier,tree.words);if(tree.count!==check.count||tree.leaves!==check.leaves||tree.depth!==check.depth)throw Error('verification disagreement');return {...check,positiveRows:geom.positive.length,words:tree.words}}
if(require.main===module){const s=Number(process.argv[2]),k=Number(process.argv[3]),cap=Number(process.argv[4]||1800000),p=parityGroup(3,s),sites=groupFormula(p,false).best.sites;
if(k<0||k>=sites.length)throw Error('cover index outside physical row');
const q=geometric(p,sites[k],sites.slice(0,k),cap),buf=Buffer.alloc(q.count*2);
for(let i=0;i<q.count;i++)buf.writeInt16LE(q.words[i],i*2);
const r={s,k,selected:sites[k],blue:sites.slice(0,k),words:q.count,leaves:q.leaves,depth:q.depth,positiveRows:q.positiveRows,SHA256Int16LE:crypto.createHash('sha256').update(buf).digest('hex')};
if(process.argv[5])fs.writeFileSync(process.argv[5],buf);
console.log(JSON.stringify(r))}
