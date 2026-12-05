function hypersimplex(n,r) {
 if(!(0<r && r<n))throw Error('Need a full-dimensional hypersimplex');
 const cells=[],rays=[],lookup=new Map();
 const get=(v)=>{const k=v.join('');if(!lookup.has(k)){lookup.set(k,rays.length);rays.push(v)}return lookup.get(k)};
 function walk(p,used) {
  if(p.length<n-1){for(let i=1;i<n;i++)if(!used.has(i)){used.add(i);p.push(i);walk(p,used);p.pop();used.delete(i)}return}
  let descent=0;
  for(let i=1;i<p.length;i++)if(p[i]<p[i-1])descent++;
  if(descent!==r-1)return;
  const z=[];
  for(let cut=0;cut<n;cut++){
   let floor=0,prevRank=0,prevTotal=0;const v=[];
   for(const rank of p){if(rank<prevRank)floor++;const total=floor+Number(rank>cut);
     v.push(total-prevTotal);prevRank=rank;prevTotal=total}
   v.push(r-prevTotal);
   if(v.some(x=>x!==0&&x!==1)||v.reduce((a,b)=>a+b)!==r)throw Error('Invalid vertex');
   z.push(get(v));
  }cells.push({rank:[...p],rays:z});
 }
 walk([],new Set());
 return {n,r,rays,cells};
}
function locate(weights,tri){
 const {n,r}=tri;
 if(weights.length!==n||weights.some(v=>v<0||v>1)||Math.abs(weights.reduce((x,y)=>x+y)-r)>1e-9)throw Error('Out of domain');
 let sum=0;const frac=weights.slice(0,-1).map(x=>(sum+=x,sum-Math.floor(sum)));
 if(frac.some(v=>v<1e-9)||frac.some((v,i)=>frac.some((w,j)=>j<i&&Math.abs(v-w)<1e-9)))return null;
 const order=frac.map((_,i)=>i).sort((a,b)=>frac[a]-frac[b]);
 const rank=frac.map((_,i)=>1+order.indexOf(i));
 const cell=tri.cells.find(c=>c.rank.every((a,i)=>a===rank[i]));
 if(!cell)throw Error('Missing simplex');
 const sorted=order.map(i=>frac[i]);
 const coeff=Array.from({length:n},(_,i)=>(i===n-1?1:sorted[i])-(i===0?0:sorted[i-1]));
 const point=Array.from({length:n},(_,i)=>cell.rays.reduce((s,id,k)=>s+coeff[k]*tri.rays[id][i],0));
 if(point.some((v,i)=>Math.abs(v-weights[i])>1e-8))throw Error('Barycentric reconstruction failed');
 return cell;
}function setupWords(n){
 const words=[],quads=[];
 for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
  if(i!==k)words.push([i,j,k]);
  for(let l=k;l<n;l++)quads.push([i,j,k,l]);
 }
 const key=t=>t[0]*n*n+t[1]*n+t[2];
 const ids=new Map(words.map((t,i)=>[key(t),i]));
 const get=(i,j,k)=>ids.get(key([i,j,k].sort((a,b)=>a-b)))??-1;
 const bars=[];
 for(const q of quads){
  const w=q.map((_,i)=>get(...q.filter((_,j)=>i!==j)));
  if(w.every(k=>k>=0))bars.push([...new Set(w)]);
 }
 return {words,get,bars};
}
function beginning(rows,n=6) {
 const tr=hypersimplex(n,3),ws=setupWords(n),nr=tr.rays.length;
 const supports=tr.rays.map(row=>row.flatMap((x,i)=>x?[i]:[]));
 const lookup=new Int16Array(nr**3);
 const triple=[];
 for(let i=0;i<nr;i++)for(let j=i;j<nr;j++)for(let k=j;k<nr;k++){
  const index=triple.length,counts=new Uint8Array(ws.words.length);
  for(const a of supports[i])for(const b of supports[j])for(const c of supports[k]){
    const t=ws.get(a,b,c);if(t!==-1)counts[t]++;
  }
  const bits=new Int32Array(6);
  for(let t=0;t<counts.length;t++)for(let h=0;h<3;h++)if((counts[t]>>h)&1)bits[2*h+Number(t>=32)]|=1<<(t%32);
  triple.push(bits);
  for(const p of [[i,j,k],[j,k,i],[k,i,j],[i,k,j],[j,i,k],[k,j,i]])lookup[(p[0]*nr+p[1])*nr+p[2]]=index;
 }
 const raw=new Int32Array(triple.flatMap(t=>[...t]));
 const chambers=tr.cells.map(c=>{
  const out=[];for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++)out.push(lookup[(c.rays[i]*nr+c.rays[j])*nr+c.rays[k]]);
  return out;
 });
 function pop(a){a-=(a>>>1)&0x55555555;a=(a&0x33333333)+((a>>>2)&0x33333333);return (((a+(a>>>4))&0x0F0F0F0F)*0x01010101)>>>24;}
 function coeff(mask){
  const lo=mask|0,hi=Math.floor(mask/2**32)|0,values=new Int16Array(triple.length);
  for(let a=0,j=0;a<triple.length;a++,j+=6){
   const hit=pop(lo&raw[j])+pop(hi&raw[j+1])+2*(pop(lo&raw[j+2])+pop(hi&raw[j+3]))+
      4*(pop(lo&raw[j+4])+pop(hi&raw[j+5]));
   values[a]=135-9*hit;
  }return values;
 }
 return {tr,chambers,coeff,lookup,nr};
}
function sixSolver(boot){
 const n=6,coords=[],idOf=new Int16Array(216),pure=[];
 for(let i=0;i<6;i++)for(let j=i;j<6;j++)for(let k=j;k<6;k++){
  let id=coords.length;coords.push([i,j,k]);if(i===k)pure[i]=id;
  for(const [a,b,c] of [[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]])idOf[(a*6+b)*6+c]=id;
 }
 const ops=[];
 for(let a=0;a<6;a++)for(let b=0;b<6;b++){
  const v=[];
  if(a!==b)coords.forEach((tr,r)=>{
   const cols=tr.map((x,i)=>x===a?i:-1).filter(i=>i>=0);
   if(!cols.length)return;
   const ids=[];
   for(let mask=0;mask<1<<cols.length;mask++){const w=[...tr];
    for(let j=0;j<cols.length;j++)if((mask>>j)&1)w[cols[j]]=b;
    ids.push(idOf[(w[0]*6+w[1])*6+w[2]]);
   }
   v.push([r,ids]);
  });ops.push(v);
 }
 function replace(t,p,q){const out=Float64Array.from(t);for(const [row,src] of ops[6*p+q]){
   let z=0;for(const i of src)z+=t[i];out[row]=z;
 }return out;}
 function solve(t,rays,depth,maxDepth,calls){
  if(++calls.n>calls.max)return false;
  let worst=0,idx=-1;
  for(let i=0;i<56;i++)if(t[i]<0){
    const [a,b,c]=coords[i],v=t[i]/(rays[a].mass*rays[b].mass*rays[c].mass);
    if(v<worst){worst=v;idx=i}
  }
  if(idx===-1)return 0;
  if(depth===maxDepth)return false;
  const [a,b,c]=coords[idx];if(a===c)return false;
  let choices=a===b||b===c?[a,c]:[a,b,c];
  if(choices.length===3){
   const positive=choices.filter(i=>t[pure[i]]!==0);
   if(positive.length===2)choices=positive;
  }
  let best=-1,p=a,q=c;
  for(const i of choices)for(const j of choices)if(i<j){
   const u=rays[i],v=rays[j];let d=0;
   for(let k=0;k<n;k++)d+=(u.v[k]/u.mass-v.v[k]/v.mass)**2;
   if(d>best){p=i;q=j;best=d;}
  }
  const u=rays[p],v=rays[q],w={v:u.v.map((x,k)=>x+v.v[k]),mass:u.mass+v.mass};
  if(5*w.mass**3>=Number.MAX_SAFE_INTEGER)return false;
  const l=[...rays],r=[...rays];l[p]=w;r[q]=w;
  const left=solve(replace(t,p,q),l,depth+1,maxDepth,calls);if(left===false)return false;
  const right=solve(replace(t,q,p),r,depth+1,maxDepth,calls);if(right===false)return false;
  return [1+6*p+q,left,right];
 }
 return function(mask,cells,maxDepth=15){
  const vals=boot.coeff(mask);const rows=[];let unresolved=0,charged=0;
  for(const cell of cells){const ts=boot.chambers[cell].map(i=>vals[i]);
    if(ts.every(x=>x>=0))continue;
    const ray=boot.tr.cells[cell].rays.map(t=>({v:boot.tr.rays[t],mass:3}));
    const count={n:0,max:1600};
    const t=solve(ts,ray,0,maxDepth,count);charged+=count.n;
    rows.push([cell,t]);if(t===false)unresolved++;
  }
  return {mask,rows,unresolved,charged};
 }
}

import fs from 'node:fs';
import {createHash} from 'node:crypto';
const [input,from,to,output]=process.argv.slice(2);
const tsv=fs.readFileSync(input);
if(createHash('sha256').update(tsv).digest('hex')!=='13fc337400495453a09b9f89a95a900b6243f9bce33ed43cd9f1a12a83f17f20')throw Error('Unrecognized census');
const rows=tsv.toString().trim().split('\n').slice(1).map(l=>l.split('\t').map(Number));
const start=Number(from),end=Number(to);
if(!Number.isInteger(start)||!Number.isInteger(end)||start<0||end<=start||end>rows.length)throw Error('Bad range');
const boot=beginning([]),worker=sixSolver(boot),cs=boot.chambers.map((_,i)=>i);
const bytes=[];let unresolved=0;
function emit(t){
 if(t===false){bytes.push(255);unresolved++;return}
 if(t===0){bytes.push(0);return}
 bytes.push(t[0]);emit(t[1]);emit(t[2]);
}
for(let i=start;i<end;i++){
 const result=worker(rows[i][0],cs);
 const trees=new Map(result.rows);
 for(const c of cs)emit(trees.get(c)??0);
}
fs.writeFileSync(output,Buffer.from(bytes));
console.log(JSON.stringify({start,end,bytes:bytes.length,unresolved}));
