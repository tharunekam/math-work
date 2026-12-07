function holeShapes(H,n){
 const permCache=new Map(), canonicalCache=new Map();
 function permutations(k){
  if(!permCache.has(k)){
   let a=[];
   function p(q,left){if(!left.length){const m=Array.from({length:1<<k},(_,w)=>q.reduce((z,v,i)=>z|((w>>i&1)<<v),0));a.push(m);return;}
    for(const v of left)p(q.concat(v),left.filter(j=>j!==v));}
   p([],Array.from({length:k},(_,i)=>i));permCache.set(k,a);
  }return permCache.get(k);
 }
 function canonical(k,masks){
  if(k===0)return "";const sorted=masks.slice().sort((a,b)=>a-b),id=k+":"+sorted.join(",");
  if(canonicalCache.has(id))return canonicalCache.get(id);
  let best=null;for(const f of permutations(k)){const val=sorted.map(x=>f[x]).sort((a,b)=>a-b).join(",");if(best===null||val<best)best=val;}
  canonicalCache.set(id,best);return best;
 }
 let stage=[[""]];for(let k=1;k<=H;k++){
  const next=new Set();
  for(const g of stage[k-1]){
   const old=g?g.split(",").map(Number):[],N=old.length;
   function choose(pos,left,pick){if(!left){
    const rows=old.slice();for(const i of pick)rows[i]|=1<<(k-1);
    for(let i=pick.length;i<3;i++)rows.push(1<<(k-1));
    if(rows.length>n)return;
    if(Array.from({length:k-1},(_,j)=>rows.every(m=>!!(m&(1<<j))===!!(m&(1<<(k-1))))).some(Boolean))return;
    next.add(canonical(k,rows));return;}
    for(let i=pos;i<=N-left;i++)choose(i+1,left-1,pick.concat(i));}
   for(let hits=0;hits<=Math.min(3,N);hits++)choose(0,hits,[]);
  }stage.push([...next]);
 }
 const sub=new Map();
 function children(k,key,n){
  const id=n+"/"+k+"/"+key;if(sub.has(id))return sub.get(id);
  const rows=key?key.split(",").map(Number):[],out=[];
  for(const v of rows){
   const bits=Array.from({length:k},(_,i)=>i).filter(i=>!(v&(1<<i)));
   const rem=rows.map(w=>bits.reduce((m,b,i)=>m|((w>>b&1)<<i),0)).filter(Boolean);
   out.push([bits.length,canonical(bits.length,rem)]);
  }
  for(let j=rows.length;j<n;j++)out.push([k,key]);
  sub.set(id,out);return out;
 }
 return {stage,canonical,children};
}

const fs=require('node:fs');
const path=require('node:path');
const source=fs.readFileSync(path.join(__dirname,'E98-shapes.tsv'),'utf8').trim().split('\n');
const possible=new Set(source.map(l=>l.split('\t')[2]));
if(possible.size!==2)throw Error('unexpected high four-hole roster');
const family=holeShapes(5,12);let maximum=0,histogram={};
for(const key of family.stage[5]){
 let total=0;
 for(const [h,k] of family.children(5,key,12)){
  const bound=[92,94,95,96,possible.has(k)?98:97,99][h];
  total+=bound;
 }
 maximum=Math.max(maximum,total);histogram[total]=(histogram[total]||0)+1;
}
if(family.stage[5].length!==439||maximum!==1169)throw Error('wrong deletion sum');
let ordinaryMinusHoles={12:124};for(let n=13;n<=18;n++)ordinaryMinusHoles[n]=Math.floor(n*ordinaryMinusHoles[n-1]/(n-3));
console.log(JSON.stringify({familyCounts:family.stage.map(a=>a.length),deletionSumHistogram:histogram,maximum,required:1170,ordinaryMinusHoles},null,2));
