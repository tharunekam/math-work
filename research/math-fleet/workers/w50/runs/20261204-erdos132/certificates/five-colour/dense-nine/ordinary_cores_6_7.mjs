/** Seven- and six-site ordinary cores in a nine-site five-colour counterexample. */
import fs from 'node:fs';
import crypto from 'node:crypto';
import {fourColourSix} from './check_dense_nine.mjs';
function sevenOrdinary(templates,sixBank){
 const oldPairs=[];for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)oldPairs.push([a,b]);
 const fives=[],fours=[];for(let m=0;m<128;m++){
   const v=Array.from({length:7},(_,i)=>i).filter(i=>m>>i&1);
   if(v.length===5)fives.push([...v,7]);if(v.length===4)fours.push([...v,7,8]);
 }
 const sixEdges=sites=>{const e=[];for(let k=0;k<6;k++)for(let j=k+1;j<6;j++)e.push(9*sites[k]+sites[j]);return e;};
 const masks5=fives.map(sixEdges),masks4=fours.map(sixEdges);
 function legal6(g,e){
   let names=0xfffff,next=0,key=0;
   for(const pos of e){let c=g[pos],v=names>>>(3*c)&7;if(v===7){v=next++;if(next>4)return true;names=names&~(7<<(3*c))|v<<(3*c);}key=4*key+v;}
   return sixBank.has(key);
 }
 function twoCircles(g,n){
   for(let x=0;x<n;x++)for(let y=x+1;y<n;y++){let seen=0,double=0;
     for(let k=0;k<n;k++)if(k!==x&&k!==y){let bit=1<<(5*g[9*x+k]+g[9*y+k]);if(double&bit)return false;double|=seen&bit;seen|=bit;}}
   return true;
 }
 const out=[];
 for(const template of templates){
   const g=new Int8Array(81).fill(-1),base=[0,0,0];
   oldPairs.forEach(([a,b],i)=>{const c=+template.w[i];g[9*a+b]=g[9*b+a]=c;base[c]++;});
   const rows=[];let circleFails=0,sixFails=0;
   for(let i=0;i<5**7;i++){const w=[];let v=i,marks=0,h=[0,0,0];for(let j=0;j<7;j++){let c=v%5;v=Math.floor(v/5);w.push(c);if(c>=3)marks++;else h[c]++;g[9*j+7]=g[9*7+j]=c;}
     if(!marks||marks>5||h.reduce((s,c,j)=>s+Math.max(0,10-c-base[j]),0)>8)continue;
     if(!twoCircles(g,8)){circleFails++;continue;}
     if(!masks5.every(e=>legal6(g,e))){sixFails++;continue;}
     rows.push({code:i,w,marks,h});
   }
   let feasiblePairs=0,validPairs=0,solutions=[],colHits=0,sixHits=0;
   for(let i=0;i<rows.length;i++){const a=rows[i];for(let s=0;s<7;s++)g[9*s+7]=g[9*7+s]=a.w[s];
     for(let j=i;j<rows.length;j++){const b=rows[j];if(a.marks+b.marks>6)continue;
       const h=base.map((c,k)=>c+a.h[k]+b.h[k]),def=h.reduce((s,x)=>s+Math.max(0,10-x),0);if(def>1)continue;
       feasiblePairs++;for(let s=0;s<7;s++)g[9*s+8]=g[9*8+s]=b.w[s];
       for(let c=0;c<5;c++){if(c>=3&&a.marks+b.marks>=6)continue;if(h.some((x,k)=>x+Number(k===c)<10))continue;
          validPairs++;g[9*7+8]=g[9*8+7]=c;
          if(!twoCircles(g,9)){colHits++;continue;}
          if(!masks4.every(e=>legal6(g,e))){sixHits++;continue;}
          solutions.push([a.code,b.code,c]);
       }
     }
   }
   out.push({root:template.id,base,eligible_spokes:rows.length,circleFails,sixFails,feasiblePairs,validPairs,colHits,sixHits,solutions,rows:rows.map(r=>r.code)});
 }
 return out;
}

function sixOrdinary(templates,sixBank,stopAtPairs=false){
 const n=6,edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
 const choose=(k)=>{let out=[];for(let mask=0;mask<64;mask++){let s=Array.from({length:6},(_,i)=>i).filter(i=>mask>>i&1);if(s.length===k)out.push(s);}return out;};
 const toEdges=(sites)=>{let ix=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)ix.push(9*sites[i]+sites[j]);return ix;};
 const one=choose(5).map(s=>toEdges([...s,6])),two=choose(4).map(s=>toEdges([...s,6,7])),three=choose(3).map(s=>toEdges([...s,6,7,8]));
 function admissible(g,indices){let names=0x7fff,next=0,w=0;for(const p of indices){const c=g[p];let v=names>>>(3*c)&7;if(v===7){v=next++;if(next===5)return true;names=(names&~(7<<(3*c)))|v<<(3*c);}w=4*w+v;}return sixBank.has(w);}
 function circle(g,k){for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){let a=0,b=0;for(let x=0;x<k;x++)if(i!==x&&j!==x){const bit=1<<(5*g[9*i+x]+g[9*j+x]);if(b&bit)return false;b|=a&bit;a|=bit;}}return true;}
 const result=[];
 for(const t of templates){
  const g=new Int8Array(81).fill(-1),base=[0,0,0];function set(i,j,c){g[9*i+j]=g[9*j+i]=c;}
  edges.forEach(([a,b],j)=>{let c=+t.w[j];set(a,b,c);base[c]++;});
  function rowTo(i,r){r.w.forEach((c,j)=>set(i,j,c));}
  const rows=[];
  for(let code=0;code<15625;code++){let v=code,m=0,w=[],h=[0,0,0];
   for(let i=0;i<6;i++){const c=v%5;v=Math.floor(v/5);if(c>=3)m++;else h[c]++;w.push(c);}
   if(!m||m>4||h.reduce((s,x,j)=>s+Math.max(0,10-x-base[j]),0)>13)continue;
   const r={code,m,h,w};rowTo(6,r);
   if(circle(g,7)&&one.every(e=>admissible(g,e)))rows.push(r);
  }
  let pairCount=0,pairHues=0,tripleCount=0,solutions=0,example=[];
  const compat=rows.map(()=>new Map);
  for(let i=0;i<rows.length;i++){const a=rows[i];rowTo(6,a);
   for(let j=i;j<rows.length;j++){const b=rows[j];if(a.m+b.m>5)continue;let h=base.map((v,k)=>v+a.h[k]+b.h[k]);if(h.reduce((s,v)=>s+Math.max(0,10-v),0)>8)continue;
    rowTo(7,b);let mask=0;for(let c=0;c<5;c++){if(a.m+b.m+Number(c>=3)>5)continue;if(h.reduce((s,v,k)=>s+Math.max(0,10-v-Number(k===c)),0)>7)continue;set(6,7,c);
      if(circle(g,8)&&two.every(e=>admissible(g,e)))mask|=1<<c;}
    if(mask){compat[i].set(j,mask);pairCount++;for(let c=0;c<5;c++)if(mask>>c&1)pairHues++;}
   }
  }
  if(!stopAtPairs){for(let i=0;i<rows.length;i++){const a=rows[i];rowTo(6,a);
   for(const [j,p] of compat[i]){const b=rows[j];rowTo(7,b);
    for(const [k,q] of compat[j]){const rr=compat[i].get(k);if(!rr)continue;const d=rows[k];if(a.m+b.m+d.m>6)continue;
     const h=base.map((v,c)=>v+a.h[c]+b.h[c]+d.h[c]);if(h.reduce((s,v)=>s+Math.max(0,10-v),0)>3)continue;
     rowTo(8,d);
     for(let x=0;x<5;x++)if(p>>x&1)for(let y=0;y<5;y++)if(rr>>y&1)for(let z=0;z<5;z++)if(q>>z&1){
       if(h.some((v,c)=>v+Number(x===c)+Number(y===c)+Number(z===c)<10))continue;
       tripleCount++;set(6,7,x);set(6,8,y);set(7,8,z);
       if(circle(g,9)&&three.every(e=>admissible(g,e))){solutions++;if(example.length<5)example.push([i,j,k,x,y,z]);}
     }
    }
   }
  }}
  result.push({root:t.id,base,spokes:rows.length,pairCount,pairHues,tripleCount,solutions,example,
     words:rows.map(r=>r.code),pairs:compat.map(v=>[...v])});
 }
 return result;
}

const [file,outDir]=process.argv.slice(2);
const raw=fs.readFileSync(file),digest=x=>crypto.createHash('sha256').update(x).digest('hex');
if(digest(raw)!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e')throw Error('changed catalogue');
const rs=raw.toString().trim().split(/\r?\n/).map(line=>{const [id,flag,n,w]=line.split(' ');return{id:+id,flag,n:+n,w};}).filter(r=>r.flag==='K');
const bank=fourColourSix(rs.filter(r=>r.n===6));
const seven=sevenOrdinary(rs.filter(r=>r.n===7&&!r.w.includes('3')),bank);
const six=sixOrdinary(rs.filter(r=>r.n===6&&!r.w.includes('3')),bank);
if(seven.length!==2||six.length!==7||seven.some(r=>r.solutions.length)||six.some(r=>r.solutions))throw Error('the search has a survivor or missing input');
fs.mkdirSync(outDir,{recursive:true});
for(const [name,data] of Object.entries({'seven-core-rows.json':seven,'six-core-pairs.json':six})){
 const t=JSON.stringify(data)+'\n';
 fs.writeFileSync(outDir+'/'+name,t);console.log(digest(t),name);
}
