import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
const dir=path.dirname(fileURLToPath(import.meta.url));
const input=JSON.parse(fs.readFileSync(path.join(dir,'pole-aggregate-proof.json'),'utf8'));
function assert(q,why){if(!q)throw Error(why);}


function physicalAdj(){function edge(i,j){if(i>j)return edge(j,i);if(i===j)return false;if(j<8)return j-i>=3&&j-i<=5;if(i<8)return j<14&&(j-8)%3===Math.floor(i/3);if(j<14)return j-i===1||j-i===5;return i<14?(i-8)%2===j-14:i===14&&j===15;}return Array.from({length:16},(_,i)=>Array.from({length:16},(_,j)=>j).reduce((s,j)=>s|(+edge(i,j)<<j),0));}
function blocks(p,adj){const n=p.sites.length,U=(1<<n)-1,b=x=>31-Math.clz32(x&-x),nb=p.sites.map(i=>p.sites.reduce((a,j,k)=>a|((adj[i]>>j&1)<<k),0)),ind=new Uint8Array(U+1),inds=[];ind[0]=1;for(let i=1;i<=U;i++)if(ind[i&(i-1)]&&!(nb[b(i)]&i)){ind[i]=1;inds.push(i)}const max=inds.filter(I=>p.sites.every((_,j)=>(I>>j&1)||(nb[j]&I))),Z=Array(n).fill(0),v=(f)=>Z.map((_,j)=>f(j)),w=(I,j)=>(I>>j)&1,base=Z.map((_,j)=>v(i=>+(i===j))).concat(max.map(I=>v(i=>2-5*w(I,i))));const owner=I=>max.filter(j=>j!==I).map(J=>v(k=>w(I,k)-w(J,k)));function choices(I,h,k){const map=new Map();for(let i=0;i<n;i++)if(!w(I,i)){let M=I&nb[i];map.set(M,(map.get(M)||0)|(1<<i))}return [...map].sort((a,b)=>b[1]-a[1]).map(([M,V])=>[V,v(i=>2*k*k*w(I,i)-100*h*h*w(M,i)-k*k+4*h*k),M]);}
function fail(I,allow){return inds.filter(J=>!(J&~allow)&&p.sites.every((_,j)=>!w(allow,j)||w(J,j)||(nb[j]&J))).map(J=>v(i=>1-2*w(I|J,i)));}
return {n,U,nb,inds,max,Z,base,owner,choices,fail};}

const us=[0,7,63,192,199,255],gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function primitive(r){const d=r.reduce(gcd,0)||1;assert(r.every(Number.isSafeInteger),'integer row');return r.map(x=>x/d);}
function units(n){return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));}
function nonnegativeDependence(rows,terms,need){
 const sum=rows[0].map(()=>0n), seen=new Set();
 for(const [i,s] of terms){assert(Number.isInteger(i)&&i>=0&&i<rows.length&&!seen.has(i),'row index');seen.add(i);
 const c=BigInt(s);assert(c>0n,'nonpositive coefficient');rows[i].forEach((v,j)=>{sum[j]+=c*BigInt(v);});}
 assert(seen.size>0&&sum.every(x=>x===0n)&&(need===undefined||seen.has(need)),'Farkas identity');
}
function inputRows(u){const B=blocks({sites:Array.from({length:16},(_,i)=>i)},physicalAdj()),I=27136;
 const orig=B.base.concat(B.owner(I),B.choices(I,1,10).map(([m,r])=>r.map(v=>m&u?v:-v)),B.fail(I,u));
 return orig.map(r=>primitive([r[0],r[3],r[6],...r.slice(8),r[1]-r[0],r[2]-r[0],r[4]-r[3],r[5]-r[3],r[7]-r[6]]));
}
function eliminate(rows){
 const j=rows[0].length-1;rows=rows.concat([units(j+1)[j]]);const pos=rows.filter(r=>r[j]>0),neg=rows.filter(r=>r[j]<0),out=new Map();
 function add(q){if(q.some(v=>v!==0)&&!out.has(q.join()))out.set(q.join(),q);}
 for(const r of rows)if(!r[j])add(r.slice(0,j));
 for(const a of pos)for(const b of neg)add(primitive(a.slice(0,j).map((v,i)=>v*(-b[j])+a[j]*b[i])));
 return [...out.values()];
}
function verify(cone,u){assert(cone.U===u&&cone.proof.length===5&&cone.charts.length===64,'cone identity');
 let rows=inputRows(u),deleted=0,terms=0;
 for(const stage of cone.proof){
 const a=eliminate(rows),take=new Set(stage.keep);assert(take.size===stage.keep.length&&stage.keep.every((i,j)=>Number.isInteger(i)&&i>=0&&i<a.length&&(!j||stage.keep[j-1]<i)),'retained indices');
 const next=stage.keep.map(i=>a[i]),basis=next.concat(units(next[0].length));let j=0;
 for(let k=0;k<a.length;k++)if(!take.has(k)){const cert=stage.erased[j++];nonnegativeDependence(basis.concat([a[k].map(x=>-x)]),cert,basis.length);terms+=cert.length;deleted++;}
 assert(stage.erased.length===j,'all erased rows enumerated');rows=next;
 }
 assert(JSON.stringify(rows)===JSON.stringify(cone.rows),'final exact projection');
 const I=848,R=Array.from({length:11},(_,i)=>1-2*(I>>i&1)),live=[];
 for(const [m,c] of cone.charts.entries()){
 assert(c.m===m,'signature');const H=Array.from({length:6},(_,k)=>R.map((v,j)=>(2*(j<3?((k+1)>>j&1):0)-v)*(2*(m>>k&1)-1))),all=rows.concat(units(11),H);
 if(c.seed){assert(c.seed.length===11&&c.seed.every(Number.isSafeInteger),'seed');assert(all.every(r=>r.reduce((v,x,j)=>v+BigInt(x)*BigInt(c.seed[j]),0n)>0n),'strict chart sample');live.push(m);}
 else nonnegativeDependence(all,c.dual);
 }
 return {U:u,retained_inequalities:rows.length,deleted,certificate_terms:terms,open_signatures:live};
}
assert(input.length===us.length,'input coverage');console.log(JSON.stringify(input.map((c,i)=>verify(c,us[i])),null,2));
