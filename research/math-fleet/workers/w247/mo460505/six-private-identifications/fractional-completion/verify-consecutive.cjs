'use strict';

function insertGroup(gs,add){const members=new Set(add),skip=new Set();let hit=true;while(hit){hit=false;for(let i=0;i<gs.length;i++)if(!skip.has(i)){let n=0;for(let x of gs[i])if(members.has(x))n++;if(n>=2){for(let x of gs[i])members.add(x);if(members.size>6)return null;skip.add(i);hit=true;}}}return [...gs.filter((_,i)=>!skip.has(i)),[...members].sort((a,b)=>a-b)];}

function directionCandidates(shadow){
 const open=shadow.filter(r=>r.length<6),complete=shadow.filter(r=>r.length===6),blocked=new Uint8Array(67*67),owner=new Int16Array(67*67).fill(-1);
 for(const r of complete)for(let i=0;i<6;i++)for(let j=0;j<i;j++)blocked[67*r[i]+r[j]]=blocked[67*r[j]+r[i]]=1;
 for(let h=0;h<open.length;h++)for(let i=0;i<open[h].length;i++)for(let j=0;j<i;j++)owner[67*open[h][i]+open[h][j]]=owner[67*open[h][j]+open[h][i]]=h;
 const candidates=[],set=new Set(),byGroup=open.map(()=>[]);
 for(let h=0;h<open.length;h++){const init=open[h],others=Array.from({length:66},(_,i)=>i+1).filter(d=>!init.includes(d)&&init.every(v=>!blocked[67*d+v])),live=init.slice();
  function grow(pos){if(live.length===6){const full=live.slice().sort((a,b)=>a-b),k=full.join(',');if(set.has(k))return;const ids=new Set();for(let i=1;i<6;i++)for(let j=0;j<i;j++){let r=owner[67*full[i]+full[j]];if(r>=0)ids.add(r);}
    for(const r of ids)if(!open[r].every(x=>full.includes(x)))return;set.add(k);let id=candidates.length,cover=[...ids].sort((a,b)=>a-b);candidates.push(full);for(const g of cover)byGroup[g].push(id);return;}
   for(let i=pos;i+6-live.length<=others.length;i++){const x=others[i];if(live.every(v=>!blocked[67*x+v])){live.push(x);grow(i+1);live.pop();}}
  }grow(0);
 }return {open,complete,candidates,byGroup};
}

function spareBlocks(blocks){
 const adj=Array.from({length:67},()=>new Uint8Array(67).fill(1));for(const B of blocks)for(let j=0;j<B.length;j++)for(let i=0;i<j;i++)adj[B[i]][B[j]]=adj[B[j]][B[i]]=0;
 const ans=[],current=[];function grow(P){if(current.length===6){ans.push(current.slice());return;}for(let i=0;i+6-current.length<=P.length;i++){let x=P[i],Q=[];for(let j=i+1;j<P.length;j++)if(adj[x][P[j]])Q.push(P[j]);if(current.length+1+Q.length<6)continue;current.push(x);grow(Q);current.pop();}}
 grow(Array.from({length:66},(_,i)=>i+1));return ans;
}

function checkNonnegativeIndex(pool,spare,coeff,index) {
 const rows=pool.candidates.concat(spare),cnt=new Float64Array(4489);if(rows.length!==coeff.length||!coeff.every(x=>Number.isSafeInteger(x)&&x>=0))throw Error('invalid multiplicities');
 const add=(B,n)=>{for(let j=1;j<6;j++)for(let i=0;i<j;i++)cnt[67*B[j]+B[i]]+=n;};
 for(const B of pool.complete)add(B,index);for(const [j,B] of rows.entries())add(B,coeff[j]);
 let eq=0;for(let b=2;b<=66;b++)for(let a=1;a<b;a++){if(cnt[67*b+a]!==index)throw Error('wrong pair multiplicity');eq++;}
 return {index,nonzeroAdditionalBlocks:coeff.filter(x=>x>0).length,least:Math.min(...coeff),greatest:Math.max(...coeff),additionalTotal:coeff.reduce((a,b)=>a+b,0),totalBlockMultiplicity:143*index,pairEquations:eq};
}

function readWeights(packed,decode) {
 const raw=decode(packed.data),out=[];let i=0;
 while(i<raw.length){let x=0,m=1;for(;;){if(i>=raw.length||m>2**28)throw Error('invalid coefficient');const v=raw[i++];x+=(v%128)*m;if(v<128)break;m*=128;}out.push(x);}
 if(out.length!==packed.columns)throw Error('column count');return out;
}

function unpackSignedDeltas(baseline,packed,decode){
 const v=baseline.slice(),u=decode(packed.data);
 let p=0,id=-1,n=0;
 function next(){let q=0,m=1;for(;;){if(p>=u.length||m>2**28)throw Error('invalid integer encoding');const b=u[p++];q+=m*(b%128);if(b<128)return q;m*=128;}}
 while(p<u.length){const gap=next(),z=next();if(gap<=0||z===0)throw Error('invalid delta');id+=gap;if(id>=v.length)throw Error('index out of range');v[id]+=z%2?-(z+1)/2:z/2;if(v[id]<0)throw Error('negative multiplicity');n++;}
 if(n!==packed.nonzero)throw Error('delta count');return v;
}

function multiCert(pool,spare,packed,decode){
 const base=readWeights(packed.center,decode),out=[checkNonnegativeIndex(pool,spare,base,packed.center.index)];
 for(const p of packed.neighbors){const x=unpackSignedDeltas(base,p,decode);out.push(checkNonnegativeIndex(pool,spare,x,p.index));}
 out.sort((a,b)=>a.index-b.index);if(out[0].index!==4999||out[1].index!==5000||out[2].index!==5001)throw Error('unexpected indices');
 const lower=out[0].index,width=out[2].index-lower;return {certificates:out,firstCoalescingSumCount:Math.ceil((lower-1)/width),everyIndexFrom:lower*Math.ceil((lower-1)/width)};
}

const fs=require('node:fs');
const path=require('node:path');
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),'utf8'));
const V=read('../witness.json');
let shadow=[];
for(const S of V.signedSections)for(const row of V.template){shadow=insertGroup(shadow,row.map(i=>Math.abs(S[i])));if(!shadow)throw Error('inconsistent section');}
for(const B of V.rootBlocks){shadow=insertGroup(shadow,B);if(!shadow)throw Error('inconsistent center block');}
const pool=directionCandidates(shadow),spare=spareBlocks(shadow);
if(pool.complete.length!==36||pool.candidates.length!==37097||spare.length!==57612)throw Error('enumeration');
console.log(JSON.stringify(multiCert(pool,spare,read('indices-4999-5001.json'),s=>Buffer.from(s,'base64')),null,2));
