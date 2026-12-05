function independentCells(){
 const dirs=[];
 function perm(a,rest){if(!rest.length){if(a.filter((v,i)=>i>0&&a[i-1]>v).length===2)dirs.push(a);return}
  for(const v of rest)perm([...a,v],rest.filter(w=>w!==v));}
 perm([],[1,2,3,4,5]);
 const rays=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<6;c++)rays.push([a,b,c]);
 const cells=dirs.map(a=>{const seq=[0,...a,0];const cell=[];
  for(let h=0;h<6;h++){const ones=[];
   for(let i=0;i<6;i++){const u=seq[i],v=seq[i+1];if(u<v?(u<=h&&h<v):(u<=h||h<v))ones.push(i)}
   if(ones.length!==3)throw Error('Bad hypersimplex vertex');
   cell.push(rays.findIndex(q=>q.every((x,j)=>x===ones[j])));
  }return cell;
 });
 if(cells.length!==66)throw Error('Bad hypersimplex dimensions');
 return {cells,rays};
}
function makeVerifier(){
 const {cells,rays}=independentCells(),lookup=new Int16Array(216).fill(-1);let n=0;
 for(let i=0;i<6;i++)for(let j=i;j<6;j++)for(let k=j;k<6;k++)if(i!==k){for(const p of [[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]])lookup[36*p[0]+6*p[1]+p[2]]=n;n++;}
 const base=new Map();
 for(let a=0;a<20;a++)for(let b=a;b<20;b++)for(let c=b;c<20;c++){
  const id=a+32*(b+32*c),terms=[];
  for(const i of rays[a])for(const j of rays[b])for(const k of rays[c]){
   const t=lookup[36*i+6*j+k];if(t>=0)terms.push(t);
  }base.set(id,terms);
 }
 return function check(bytes,rows,start,end){
  let pos=0,leaves=0,branches=0,certified=0;const missing=[];
  for(let row=start;row<end;row++){
   const mask=rows[row][0],accepted=Array.from({length:50},(_,i)=>Math.floor(mask/2**i)%2);
   const vectors=rays.map(s=>Array.from({length:6},(_,i)=>s.includes(i)?1:0));
   const codes=new Map(vectors.map((v,i)=>[v.join(','),i]));const decomposition=Array(20).fill(null);
   const cache=new Map();
   function contract(i,j,k){
    if(i>j){let v=i;i=j;j=v}if(j>k){let v=j;j=k;k=v}if(i>j){let v=i;i=j;j=v}
    if(k>=32768)throw Error('Too many distinct rays in one representative');
    const key=i+32768*(j+32768*k);let val=cache.get(key);if(val!==undefined)return val;
    if(k<20){let hits=0;for(const w of base.get(i+32*(j+32*k)))hits+=accepted[w];val=135-9*hits}
    else{const [a,b]=decomposition[k];val=contract(i,j,a)+contract(i,j,b);}
    if(!Number.isSafeInteger(val))throw Error('Unsafe integer contraction');
    cache.set(key,val);return val;
   }
   function merge(a,b){
    const w=vectors[a].map((x,k)=>x+vectors[b][k]);const code=w.join(',');let id=codes.get(code);
    if(id===undefined){id=vectors.length;codes.set(code,id);vectors.push(w);decomposition.push([a,b]);}
    return id;
   }
   function verify(v,depth){
    if(depth>16||pos>=bytes.length)throw Error('Invalid tree bounds');
    const kind=bytes[pos++];
    if(kind===0){for(let a=0;a<6;a++)for(let b=a;b<6;b++)for(let c=b;c<6;c++){
      if(contract(v[a],v[b],v[c])<0)throw Error('Negative contraction in row '+row);}
     leaves++;return;
    }
    const p=Math.floor((kind-1)/6),q=(kind-1)%6;
    if(kind===255||p<0||q<=p||q>=6)throw Error('Invalid internal split');
    branches++;const w=merge(v[p],v[q]),l=[...v],r=[...v];l[p]=w;r[q]=w;
    verify(l,depth+1);verify(r,depth+1);
   }
   cells.forEach((c,k)=>{if(bytes[pos]===255){pos++;missing.push([row,k])}else{verify(c,0);certified++}});
  }
  if(pos!==bytes.length||certified+missing.length!==66*(end-start))throw Error('Unconsumed certificate');
  return {start,end,leaves,branches,certified,missing};
 };
}function supplementVerifier(){
 const {cells,rays}=independentCells(),bas=rays.map(v=>Array.from({length:6},(_,i)=>v.includes(i)?1n:0n));
 const words=[];
 for(let i=0;i<6;i++)for(let j=i;j<6;j++)for(let k=j;k<6;k++)if(i!==k)words.push([i,j,k]);
 const pairs=[];
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)pairs.push([i,j]);
 const smaller=words.filter(t=>t[2]<5),labels=new Map(smaller.map((t,i)=>[t.join(','),i]));
 const quad=[];
 for(let i=0;i<5;i++)for(let j=i;j<5;j++)for(let k=j;k<5;k++)for(let l=k;l<5;l++)quad.push([i,j,k,l]);
 const ensure=(b,msg)=>{if(!b)throw Error(msg)};
 const sum=(v)=>v.reduce((s,x)=>s+x,0n);
 function init(mask){
  const raw=BigInt(mask),accepted=Array.from({length:6},()=>Array.from({length:6},()=>Array(6).fill(0n)));
  words.forEach(([i,j,k],t)=>{if((raw>>BigInt(t))&1n){for(const [a,b,c] of [[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]])accepted[a][b][c]=1n}});
  const pairCurv=pairs.map(([i,j])=>{
   const val=3n*(accepted[i][j][j]-accepted[i][i][j]);
   return Array.from({length:6},(_,v)=>3n*(accepted[v][i][i]+accepted[v][j][j]-2n*accepted[v][i][j])+
    (BigInt(v===j)-BigInt(v===i))*val);
  });
  const moments=new Map();
  function gaps(a,b){
   const aa=a.join(','),bb=b.join(','),key=aa<bb?aa+'|'+bb:bb+'|'+aa;let g=moments.get(key);
   if(g)return g;
   const s=5n*sum(a)*sum(b);
   g=accepted.map(t=>{let v=0n;for(let j=0;j<6;j++)if(a[j])for(let k=0;k<6;k++)if(b[k])v+=a[j]*b[k]*t[j][k];return s-9n*v});
   moments.set(key,g);return g;
  }
  const cached=new Set();
  function verify(tree,vs,stats){
   ensure(Array.isArray(tree),'Invalid claim');const tag=tree[0];stats[tag]=(stats[tag]??0)+1;
   if(tag==='Q'){
    const [,p,q,expected]=tree,cacheKey='q'+p+','+q+','+expected;
    if(cached.has(cacheKey))return;
    ensure(Number.isInteger(p)&&Number.isInteger(q)&&0<=p&&p<q&&q<6,'Bad quotient');
    const image=new Set(),map=k=>k===q?p:k-Number(k>q);
    words.forEach(([i,j,k])=>{if(accepted[i][j][k]){
     const vals=[map(i),map(j),map(k)].sort((a,b)=>a-b);
     ensure(vals[0]!==vals[2],'Monochromatic quotient');image.add(vals.join(','));
    }});
    for(const qd of quad)ensure(!qd.every((_,i)=>image.has(qd.filter((_,j)=>i!==j).join(','))),'Tetrahedral quotient');
    ensure([...image].reduce((s,k)=>s+2**labels.get(k),0)===expected,'Incorrect image mask');
    cached.add(cacheKey);return;
   }
   if(tag==='A'){
    const [,p,q]=tree,pair=pairs.findIndex(v=>v[0]===p&&v[1]===q);
    ensure(pair>=0&&pairCurv[pair].every(x=>x>=0n),'Invalid global curvature');return;
   }
   if(tag==='S'){
    const [,p,q,left,right]=tree;ensure(Number.isInteger(p)&&Number.isInteger(q)&&0<=p&&p<q&&q<6,'Bad split');
    const gcd=(a,b)=>b?gcd(b,a%b):a;
    const w=vs[p].map((x,k)=>x+vs[q][k]),g=w.reduce(gcd,0n);const ray=w.map(x=>x/g);
    const a=[...vs],b=[...vs];a[p]=ray;b[q]=ray;verify(left,a,stats);verify(right,b,stats);return;
   }
   if(tag==='C'){
    for(let a=0;a<6;a++)for(let b=a;b<6;b++){
     const g=gaps(vs[a],vs[b]);
     for(let c=b;c<6;c++)ensure(sum(vs[c].map((x,i)=>x*g[i]))>=0n,'Negative cubic coefficient');
    }return;
   }
   ensure(tag==='L'||tag==='M','Unknown claim');
   const ws=tree[1],seen=new Set();let total=0n;
   for(const [i,w] of ws){
    ensure(Number.isInteger(i)&&i>=0&&i<(tag==='L'?15:6)&&!seen.has(i),'Bad multiplier index');seen.add(i);
    ensure(Number.isSafeInteger(w)&&w!==0&&(tag==='M'||w>0),'Invalid multiplier');total+=BigInt(w);
   }
   ensure(total>0n,'Nonpositive multiplier total');
   if(tag==='L'){
    for(const r of vs)ensure(sum(ws.map(([i,w])=>BigInt(w)*sum(r.map((x,k)=>x*pairCurv[i][k]))))>=0n,'Negative mixture of curvatures');
   }else{
    for(let a=0;a<6;a++)for(let b=a;b<6;b++){const g=gaps(vs[a],vs[b]);
     ensure(sum(ws.map(([i,w])=>BigInt(w)*g[i]))>=0n,'Negative stationary coefficient');
    }
   }
  }
  return (cell,tree,stats)=>verify(tree,cells[cell].map(i=>bas[i]),stats);
 }
 return init;
}
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
const root=process.argv[2]||'.';
const read=p=>fs.readFileSync(path.join(root,p));
const hash=b=>createHash('sha256').update(b).digest('hex');
const tsv=read('six-colour-maximal-representatives.tsv');
if(hash(tsv)!=='13fc337400495453a09b9f89a95a900b6243f9bce33ed43cd9f1a12a83f17f20')throw Error('Unrecognized census');
const rows=tsv.toString().trim().split('\n').slice(1).map(l=>l.split('\t').map(Number));
const plan=JSON.parse(read('first-pass.json')),verify=makeVerifier(),rescue=supplementVerifier();
const missing=new Set(),stats={},files={};let simple=0,covered=0,leaves=0,branches=0,next=0,prev=-1,check;
for(const part of plan.parts){
 if(part.start!==next||part.end<=part.start||part.end>rows.length)throw Error('Invalid partition');
 const name='cones/'+String(part.start).padStart(5,'0')+'.bin',bytes=read(name);files[name]=hash(bytes);
 const v=verify(bytes,rows,part.start,part.end);simple+=v.certified;leaves+=v.leaves;branches+=v.branches;next=part.end;
 for(const [r,c] of v.missing)missing.add(66*r+c);
}
if(next!==41138)throw Error('Incomplete roster');
for(let start=0;start<rows.length;start+=2048){
 const name='supplement/'+String(start).padStart(5,'0')+'.json',data=read(name);files[name]=hash(data);
 for(const [r,c,tree] of JSON.parse(data)){
  if(!Number.isInteger(r)||r<start||r>=start+2048||!Number.isInteger(c)||c<0||c>=66||!missing.delete(66*r+c))throw Error('Out-of-scope or duplicate case');
  if(prev!==r){prev=r;check=rescue(rows[r][0])}check(c,tree,stats);covered++;
 }
}
if(missing.size||simple+covered!==41138*66)throw Error('Missing chambers');
console.log(JSON.stringify({models:41138,labelled:rows.reduce((s,x)=>s+x[1],0),chambers:simple+covered,
 primary_certified:simple,primary_leaves:leaves,primary_branches:branches,supplement:covered,statement:'Six-color maximum 5/9',
 supplement_nodes:stats,files},null,2));
