import fs from 'node:fs';
import assert from 'node:assert/strict';
const here=new URL('.',import.meta.url);
const read=name=>fs.readFileSync(new URL(name,here),'utf8');
const inputs=JSON.parse(read('catalogues.json'));
function residualBounds(cat,S,des,del){const block=Array.from({length:67},()=>new Int16Array(67).fill(-1));for(const [j,h]of del.entries())for(const x of cat[h])for(const y of cat[h])if(x!==y)block[x][y]=j;
 const key=r=>r.slice().sort((a,b)=>a-b).join(','),want=new Set(des.map(key)),C=[];for(let a=1;a<=66;a++)for(let b=1;b<a;b++){const j=block[a][b];if(j<0)continue;for(let c=1;c<b;c++){const k=block[a][c],m=block[b][c];if(k<0||m<0||j===k)continue;const v=[c,b,a];C.push({p:v,blocks:[j,k,m],must:want.has(key(v)),pairs:[[a,b],[a,c],[b,c]]});}}
 const use=new Uint8Array(67*67),deb=new Uint16Array(del.length),par=new Uint8Array(del.length*67),last=new Int16Array(del.length).fill(-1);C.sort((a,b)=>Number(b.must)-Number(a.must));C.forEach((v,i)=>v.blocks.forEach(j=>last[j]=i));for(const q of des){const [x,y,z]=q;if(block[x][y]>=0&&block[x][y]===block[x][z]&&block[x][z]===block[y][z])for(const [a,b]of[[x,y],[x,z],[y,z]])use[Math.max(a,b)*67+Math.min(a,b)]+=1;}let nodes=0,witness=[];
 function dfs(i){nodes++;if(i===C.length){if(deb.some(v=>v%3)||par.some(Boolean))return false;witness.push(C.map(v=>v.q));return false;}const v=C[i],end=v.blocks.filter(j=>last[j]===i);
 for(let q=v.must?1:0;q<=4;q++){if(v.pairs.some(([x,y])=>use[x*67+y]+q>4))continue;v.q=q;for(let j=0;j<3;j++){const [x,y]=v.pairs[j],h=v.blocks[j];use[x*67+y]+=q;deb[h]+=q;if(q%2){par[67*h+x]^=1;par[67*h+y]^=1;}}
 let allowed=end.every(h=>deb[h]%3===0&&cat[del[h]].every(a=>par[67*h+a]===0));if(allowed&&dfs(i+1))return true;
 for(let j=0;j<3;j++){const [x,y]=v.pairs[j],h=v.blocks[j];use[x*67+y]-=q;deb[h]-=q;if(q%2){par[67*h+x]^=1;par[67*h+y]^=1;}}}
 return false;}
 const result=dfs(0);return{nodes,cross:C.length,witness,C:C.map(({p,blocks,pairs,must})=>({p,blocks,pairs,must}))};}
function signFeasible(p,del,C,vol){const n=133,used=new Uint8Array(n*n),par=Array.from({length:del.length},()=>new Uint8Array(n));function pair(x,y){return n*Math.max(x,y)+Math.min(x,y);}for(const h of del){const k=p.cat[h];for(const t of p.des)if(t.every(x=>k.includes(x)))for(let i=0;i<3;i++)for(let j=0;j<i;j++)used[pair(2*t[i]-1,2*t[j]-1)]=1;}
const pat=[];for(let i=0;i<C.length;i++){const r=C[i],q=vol[i],l=[];for(let mask=0;mask<256;mask++){const lifts=[];for(let e=0;e<8;e++)if(mask>>e&1)lifts.push(e);if(lifts.length!==q||(r.must&&(mask&1)===0))continue;if(lifts.some((x,j)=>lifts.slice(0,j).some(y=>[1,2,4].includes(x^y))))continue;const edges=[],inc=[];for(const e of lifts){for(let j=0;j<3;j++){const [u,v]=r.pairs[j],a=2*u-1+(e>>r.p.indexOf(u)&1),b=2*v-1+(e>>r.p.indexOf(v)&1);edges.push(pair(a,b));inc.push([r.blocks[j],a],[r.blocks[j],b]);}}if(edges.every(x=>!used[x]))l.push({mask,edges,inc});}pat.push({l,i});}pat.sort((x,y)=>x.l.length-y.l.length);const last=Array.from({length:del.length},()=>new Int8Array(n).fill(-1));pat.forEach(({l},i)=>{for(const v of l)for(const [h,a]of v.inc)last[h][a]=i;});const close=pat.map((_,i)=>{const r=[];last.forEach((z,h)=>z.forEach((v,a)=>{if(v===i)r.push([h,a]);}));return r;});let nodes=0,survivors=0,first=null;const sel=[];function dfs(i){nodes++;if(i===pat.length){survivors++;if(!first)first=sel.slice();return;}const {l,i:id}=pat[i];for(const v of l){if(v.edges.some(x=>used[x]))continue;for(const x of v.edges)used[x]=1;for(const [h,a]of v.inc)par[h][a]^=1;sel[id]=v.mask;if(close[i].every(([h,a])=>!par[h][a]))dfs(i+1);for(const [h,a]of v.inc)par[h][a]^=1;for(const x of v.edges)used[x]=0;}}
dfs(0);return{nodes,survivors,first};}

const receipts=[];
for(const p of inputs){
 const mandatory=p.cat.map((q,i)=>({i,n:q.filter(x=>p.section.includes(x)).length})).filter(z=>z.n===2).map(z=>z.i);
 assert.equal(mandatory.length,6);
 const arr=[];let volumeNodes=0,signNodes=0,surviving=0,checked=0;
 for(let j=-1;j<143;j++)if(!mandatory.includes(j)){
  const del=j<0?mandatory:[...mandatory,j];
  const o=residualBounds(p.cat,p.section,p.des,del);volumeNodes+=o.nodes;checked++;
  for(const q of o.witness){
   const z=signFeasible(p,del,o.C,q);arr.push({extra:j,crossVolumes:q,nodes:z.nodes,signPatterns:z.survivors});
   signNodes+=z.nodes;surviving+=z.survivors;
  }
 }
 assert.equal(checked,138);assert.equal(arr.length,12);assert.equal(surviving,0);
 receipts.push({catalogue:p.catalogueNumber,checked,volumeNodes,projectedPatterns:arr.length,signNodes,surviving,arr});
}
console.log(JSON.stringify(receipts));

const secondary=[1,25,26,38,41,42,45,53,58,65,28,29,9];
assert.equal(inputs[0].cat.filter(b=>b.filter(x=>secondary.includes(x)).length===2).length,9);
