import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
const local=d=>fileURLToPath(new URL(d,import.meta.url));
const root=local('../../../');
const models=readFileSync(root+'certificates/models.tsv','utf8').trim().split('\n');
const ten=JSON.parse(readFileSync(local('L10-primary.json'),'utf8')).patterns;
const large=readFileSync(root+'certificates/small-palette/small-physical-spectra.jsonl','utf8').trim().split('\n').map(JSON.parse);
function chart(n,word,ref){
  const mat=Array.from({length:n},()=>[]),freq=[];
  let m=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const h=Number(word[m++]);mat[i][j]=h;freq[h]=(freq[h]??0)+1;
  }
  assert.equal(m,word.length);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)
    if(mat[i][j]===mat[i][k]&&mat[i][k]===mat[j][k])return null;
  return {n,ref,freq};
}
const ranges=[];
for(const line of models){
  const [id,keep,n,w]=line.split(/\s+/);if(keep==='K')ranges.push(chart(Number(n),w,'catalogue/'+id));
}
for(let i=0;i<ten.length;i++)if(Math.max(...ten[i])<=4)ranges.push(chart(10,ten[i],'L10/'+i));
for(const r of large)ranges.push(chart(r.n,r.lex_word,'physical/'+[r.n,r.k,r.family,r.class_index].join('/')));
const critical=[];
for(const r of ranges){
  if(!r)continue;
  const h=r.freq.length;
  for(let k=Math.max(2,h);k<=7;k++){
    if(r.n<2*k)continue;
    const all=r.n*(r.n-1)/2;
    const nonDiameter=k===h?all-Math.min(...r.freq):all;
    assert.ok(nonDiameter<=(k-1)*r.n,JSON.stringify(r));
    critical.push({...r,k,nonDiameter,bound:(k-1)*r.n});
  }
}
function maxima(){
 const p=7,n=p*p;
 const norm=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>{
   const x=i%p-j%p,y=Math.floor(i/p)-Math.floor(j/p);return (x*x+y*y)%p;
 }));
 const out=[];
 for(let mask=1;mask<64;mask++){
   const adj=norm.map(r=>r.map(d=>d>0&&!!(mask&(1<<(d-1)))));
   let best=[],nodes=0;
   function extend(P,C){
     nodes++;if(C.length+P.length<=best.length)return;
     if(!P.length){best=C.slice();return;}
     let remaining=P.slice(),order=[],bound=[],colour=0;
     while(remaining.length){
       colour++;const band=[];
       remaining=remaining.filter(v=>{
         if(band.every(w=>!adj[v][w])){
           band.push(v);order.push(v);bound.push(colour);return false;
         }return true;
       });
     }
     for(let j=order.length-1;j>=0;j--){
       if(C.length+bound[j]<=best.length)return;
       const v=order[j];
       extend(order.slice(0,j).filter(w=>adj[w][v]),C.concat(v));
     }
   }
   extend(Array.from({length:n-1},(_,i)=>i+1).filter(v=>adj[0][v]),[0]);
   for(let i=0;i<best.length;i++)for(let j=0;j<i;j++)assert.ok(adj[best[i]][best[j]]);
   out.push({mask,numberOfNorms:mask.toString(2).split('1').length-1,maximum:best.length,clique:best,nodes});
 }
 assert.deepEqual([1,2,3,4,5,6].map(k=>Math.max(...out.filter(x=>x.numberOfNorms===k).map(x=>x.maximum))),[2,4,7,9,14,49]);
 return out;
}
console.log(JSON.stringify({critical,maxima:maxima()},null,2));
