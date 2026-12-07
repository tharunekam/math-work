function directGraph(maxN,which,seedMask=-1) {
const mask = n=>(1<<n)-1, bit = (m,i)=>(m>>>i)&1, id=x=>31-Math.clz32(x&-x);
const pc=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
const n0=which===0?5:6, forced=which===0?[[0,1],[1,2],[3,4]]:[[0,1],[2,3],[4,5]];
const profile=Array.from({length:maxN+1},()=>({all:0,rank:0,her:0,special:0,unexpected:0}));
function part(rows,scope){
 let a=0,b=0;for(let i=0;i<rows.length;i++){const r=rows[i]&scope;if(bit(scope,i)&&r){a|=1<<i;if(b===0)b=r;}}if(!b)return true;const l=a^b;for(let j=a;j;j&=j-1){const i=id(j);if((rows[i]&scope)!==(bit(l,i)?b:l))return false;}return true;
}
function good(rows){
 const n=rows.length,U=mask(n);for(let i=0;i<n;i++)for(let j=0;j<i;j++){const ri=rows[i],rj=rows[j], cm=ri&rj;if(bit(ri,j)){for(let a=cm;a;a&=a-1)if(rows[id(a)]&cm)return false;}else if(!part(rows,U&~(ri|rj|1<<i|1<<j)))return false;
 for(let a=cm;a;a&=a-1){const bcan=(a&(a-1))&~rows[id(a)];for(let b=bcan;b;b&=b-1)if((b&(b-1))&~rows[id(b)])return false;}
 }return true;}
function rank(rows){
 const n=rows.length,r=[];for(let i=1;i<n;i++){const a=new Uint8Array(n-1);for(let j=1;j<n;j++)a[j-1]=(bit(rows[i],0)+bit(rows[j],0)+3-bit(rows[i],j))%3;r.push(a);}
 let row=0;for(let j=0;j<n-1&&row<n-1;j++){let ix=row;while(ix<n-1&&!r[ix][j])++ix;if(ix===n-1)continue;[r[ix],r[row]]=[r[row],r[ix]];const t=r[row][j];for(let i=row+1;i<n-1;i++){if(!r[i][j])continue;const v=(t*r[i][j])%3;for(let k=j;k<n-1;k++)r[i][k]=(r[i][k]+(3-v)*r[row][k])%3;}if(++row>4)return row;}
 return row;}
function finish(rows){let zero=0;const twins=new Map;for(const x of rows){zero+=x===0;twins.set(x,(twins.get(x)||0)+1);}if(zero>=2||Array.from(twins.values()).some(v=>v>=3))return true;return false;}
const samples=[]; function visit(rs){let n=rs.length;const stat=profile[n];stat.all++;if(rank(rs)>4)return;stat.rank++;if(!good(rs))return;stat.her++;if(n===maxN){if(finish(rs))stat.special++;else {stat.unexpected++;if(samples.length<5)samples.push(rs.slice());}return;}for(let x=0;x<(1<<n);x++){const nxt=rs.map((r,i)=>r|(bit(x,i)<<n));nxt.push(x);visit(nxt);}}
const pairs=[];for(let j=0;j<n0;j++)for(let i=0;i<j;i++)if(!forced.some(([a,b])=>a===i&&b===j))pairs.push([i,j]);for(let t=0;t<(1<<pairs.length);t++){if(seedMask>=0&&seedMask!==t)continue;const rs=Array(n0).fill(0);for(const [i,j] of [...forced,...pairs.filter((_,i)=>bit(t,i))]){rs[i]|=1<<j;rs[j]|=1<<i;}visit(rs);}return {n0,which,maxN,seeds:1<<pairs.length,profile,samples};}

function catalogue(){ const mask=n=>(1<<n)-1,bit=(m,i)=>(m>>>i)&1,id=x=>31-Math.clz32(x&-x);function part(rows,scope){
 let a=0,b=0;for(let i=0;i<rows.length;i++){const r=rows[i]&scope;if(bit(scope,i)&&r){a|=1<<i;if(b===0)b=r;}}if(!b)return true;const l=a^b;for(let j=a;j;j&=j-1){const i=id(j);if((rows[i]&scope)!==(bit(l,i)?b:l))return false;}return true;
}
function good(rows){
 const n=rows.length,U=mask(n);for(let i=0;i<n;i++)for(let j=0;j<i;j++){const ri=rows[i],rj=rows[j], cm=ri&rj;if(bit(ri,j)){for(let a=cm;a;a&=a-1)if(rows[id(a)]&cm)return false;}else if(!part(rows,U&~(ri|rj|1<<i|1<<j)))return false;
 for(let a=cm;a;a&=a-1){const bcan=(a&(a-1))&~rows[id(a)];for(let b=bcan;b;b&=b-1)if((b&(b-1))&~rows[id(b)])return false;}
 }return true;}
function rank(rows){
 const n=rows.length,r=[];for(let i=1;i<n;i++){const a=new Uint8Array(n-1);for(let j=1;j<n;j++)a[j-1]=(bit(rows[i],0)+bit(rows[j],0)+3-bit(rows[i],j))%3;r.push(a);}
 let row=0;for(let j=0;j<n-1&&row<n-1;j++){let ix=row;while(ix<n-1&&!r[ix][j])++ix;if(ix===n-1)continue;[r[ix],r[row]]=[r[row],r[ix]];const t=r[row][j];for(let i=row+1;i<n-1;i++){if(!r[i][j])continue;const v=(t*r[i][j])%3;for(let k=j;k<n-1;k++)r[i][k]=(r[i][k]+(3-v)*r[row][k])%3;}if(++row>4)return row;}
 return row;}
function finish(rows){let zero=0;const twins=new Map;for(const x of rows){zero+=x===0;twins.set(x,(twins.get(x)||0)+1);}if(zero>=2||Array.from(twins.values()).some(v=>v>=3))return true;return false;}

function canon(rs){
 const n=rs.length,bits=(x)=>{let k=0;for(;x;x&=x-1)k++;return k;}, points=rs.map((_,i)=>i);
 function refine(groups){for(;;){const m=groups.map(c=>c.reduce((t,x)=>t|1<<x,0));const g=[];for(const c of groups){const h=new Map;for(const v of c){const k=m.map(t=>bits(t&rs[v])).join(',');if(!h.has(k))h.set(k,[]);h.get(k).push(v)}for(const k of [...h.keys()].sort())g.push(h.get(k));}if(g.length===groups.length)return g;groups=g;}}
 function rec(groups){groups=refine(groups);const ix=groups.findIndex(c=>c.length>1);if(ix<0){const a=groups.flat();const mask=a.map(i=>a.reduce((t,j,k)=>t|((rs[i]>>>j)&1)<<k,0));return {key:mask.map(v=>v.toString(36).padStart(2,'0')).join(''),mask,perm:a};}
 const c=groups[ix],seen=new Set;let best;for(const v of c){const same=c.filter(j=>j!==v&&((rs[j]^rs[v])&~((1<<j)|(1<<v)))===0);if(same.some(j=>seen.has(j)))continue;seen.add(v);const next=groups.slice();next.splice(ix,1,[v],c.filter(x=>x!==v));const out=rec(next);if(!best||out.key<best.key)best=out;}return best;}
 return rec([points]);}

const levels=Array.from({length:11},()=>new Map);const terminal={};const stage=Array.from({length:11},()=>({extensions:0,minor:0,geom:0,pass:0}));
function accept(rs){let st=stage[rs.length];st.extensions++;if(rank(rs)>4){st.minor++;return;}if(!good(rs)){st.geom++;return;}st.pass++;const ca=canon(rs);levels[rs.length].set(ca.key,ca.mask);}
for(let type=0;type<2;type++){const n=type?6:5,forced=type?[[0,1],[2,3],[4,5]]:[[0,1],[1,2],[3,4]];const pairs=[];for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(!forced.some(([a,b])=>a===i&&b===j))pairs.push([i,j]);for(let t=0;t<1<<pairs.length;t++){const rs=Array(n).fill(0);for(const [i,j] of [...forced,...pairs.filter((_,i)=>bit(t,i))]){rs[i]|=1<<j;rs[j]|=1<<i;}accept(rs);}}
for(let n=5;n<10;n++){for(const rs of levels[n].values())for(let t=0;t<1<<n;t++)accept([...rs.map((r,i)=>r|bit(t,i)<<n),t]);}
let bad=[];for(const rs of levels[10].values()){if(!finish(rs))bad.push(rs);const twin=[...new Set(rs)].filter(x=>rs.filter(y=>x===y).length>=3);const iso=rs.filter(x=>x===0).length;const key=iso>=2?'two_isolates':twin.some(x=>x===0)?'three_isolates':twin.some(x=>(x&(x-1))===0)?'three_leaves':'other';terminal[key]=(terminal[key]||0)+1;}
return {levels:levels.map(m=>[...m.values()].sort((a,b)=>a.join().localeCompare(b.join()))),stage,terminal,bad};}

const args = process.argv.slice(2);
if (args.includes("--labelled")) {
  console.log(JSON.stringify([directGraph(10,0),directGraph(10,1)],null,2));
} else {
  const result = catalogue();
  if (result.bad.length || result.terminal.three_leaves !== 52 ||
      Object.keys(result.terminal).length !== 1) throw new Error("ten-site terminal condition failed");
  console.log(JSON.stringify(result,null,2));
}
