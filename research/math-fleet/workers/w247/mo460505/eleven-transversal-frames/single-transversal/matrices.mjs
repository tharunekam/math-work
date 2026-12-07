import assert from 'node:assert/strict';
import fs from 'node:fs';
function oneSpreadMatrices(t,allowed='AB',cap=Infinity){
 const n=13-t,p=[],pvec={A:[0,0,0,0,0,...Array(3-t).fill(1),2,2,2,2,2],B:[0,0,0,0,...Array(6-t).fill(1),2,2,3]};
 for(const v of allowed)p.push(pvec[v]);const R=[],results=[],stages=Array(7).fill(0),tried=Array(7).fill(0);let cut=false;
 function canonical(rows){
   const k=rows.length;
   function extend(groups,used,d){
     if(d===k)return true;
     for(let i=0;i<k;i++)if(!(used>>i&1)){
       const v=rows[i],next=[];let pos=0,cmp=0;
       for(const G of groups){const part=[[],[],[],[]];for(const j of G)part[v[j]].push(j);
         for(let h=0;h<4;h++)if(part[h].length){next.push(part[h]);
          for(let m=0;m<part[h].length;m++){if(!cmp)cmp=h-rows[d][pos];pos++;}
         }
       }
       if(cmp<0)return false;
       if(cmp===0&&!extend(next,used|1<<i,d+1))return false;
     }
     return true;
   }
   return extend([Array.from({length:n},(_,i)=>i)],0,0);
 }
 function fill(sum,groups){
   const d=R.length;stages[d]++;
   if(d===5){const v=sum.map(x=>6-x),sig=v.slice().sort((a,b)=>a-b).join(',');
     if(!p.some(q=>q.join(',')===sig)||R.some(row=>row.reduce((s,x,j)=>s+x*v[j],0)!==11-t))return;
     for(let j=1;j<n;j++)if(groups[j]===groups[j-1]&&v[j]<v[j-1])return;
     R.push(v);tried[6]++;if(canonical(R)){stages[6]++;results.push(R.map(l=>l.slice()));if(results.length>=cap)cut=true;}R.pop();return;
   }
   for(const prof of p){const cnt=[0,0,0,0];for(let x of prof)cnt[x]++;
     const v=Array(n),dots=Array(d).fill(0);
     function next(i){
       if(cut)return;
       if(i===n){if(dots.some(x=>x!==11-t))return;R.push(v);tried[d+1]++;
         if(canonical(R)){let g=0;const gp=v.map((x,j)=>{if(j&&(groups[j]!==groups[j-1]||v[j]!==v[j-1]))g++;return g;});fill(sum.map((x,j)=>x+v[j]),gp);}R.pop();return;
       }
       const lo=i&&groups[i]===groups[i-1]?v[i-1]:0;
       for(let x=lo;x<=3;x++)if(cnt[x]&&sum[i]+x<=6&&sum[i]+x+3*(5-d)>=6){
         let ok=true;for(let r=0;r<d;r++)if(dots[r]+R[r][i]*x>11-t){ok=false;break;}if(!ok)continue;
         v[i]=x;cnt[x]--;for(let r=0;r<d;r++)dots[r]+=R[r][i]*x;
         next(i+1);for(let r=0;r<d;r++)dots[r]-=R[r][i]*x;cnt[x]++;
       }
     }
     next(0);if(cut)break;
   }
 }
 fill(Array(n).fill(0),Array(n).fill(0));return {results,stages,tried,cut};
}
const t=Number(process.argv[2]??1),allow=process.argv[3]??'AB';
assert([0,1,2,3].includes(t));assert(['A','B','AB'].includes(allow));
const a=oneSpreadMatrices(t,allow);assert(!a.cut);
const counts={};for(const R of a.results){const kind=R.filter(r=>!r.includes(3)).length,tr=t+R[0].filter((_,j)=>R.every(r=>r[j]===1)).length;const code=kind+','+tr;counts[code]=(counts[code]||0)+1;}
if(t===1&&allow==='AB'){
 const parts=[0,1,2,3].flatMap(i=>JSON.parse(fs.readFileSync(new URL('./matrices-'+i+'.json',import.meta.url))));
 assert.deepEqual(a.results.map(r=>r.map(v=>v.join('')).join('/')),parts);
 assert.deepEqual(counts,JSON.parse(fs.readFileSync(new URL('./summary.json',import.meta.url))).counts);
}
if(t===2&&allow==='B')assert.equal(a.results.length,112);
if(t===3&&allow==='B')assert.equal(a.results.length,17);
console.log(JSON.stringify({t,allow,count:a.results.length,stages:a.stages,extensions:a.tried,counts}));
