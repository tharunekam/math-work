'use strict';
function explorer(){
 const n=15,V=Array.from({length:n},(_,i)=>i),ts=[],qm=[],qs=[],id=new Uint16Array(1<<n);id.fill(65535);
 for(let i of V)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){const m=1<<i|1<<j|1<<k;id[m]=ts.length;ts.push([i,j,k,m]);}
 for(let i of V)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++){const t=[i,j,k,l],m=t.reduce((s,v)=>s|1<<v,0);qm.push(m);qs.push(t.map(z=>id[m^1<<z]));}
 const bit=(m,v)=>!!(m&1<<v),pc=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
 let seed=1;const random=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)/4294967296;},pick=a=>a[Math.floor(random()*a.length)];
 function setup(rows){
  const F=new Uint8Array(ts.length),lost=[],coveredBy=ts.map(()=>[]);
  for(let t=0;t<ts.length;t++){const [i,j,k]=ts[t];F[t]=+(bit(rows[i],j)&&bit(rows[i],k)||bit(rows[j],i)&&bit(rows[j],k)||bit(rows[k],i)&&bit(rows[k],j));}
  for(let q=0;q<qs.length;q++)if(qs[q].every(t=>!F[t])){let r=lost.length;lost.push(qs[q]);for(let t of qs[q])coveredBy[t].push(r);}
  return {F,lost,coveredBy};
 }
 function cover(x,base=[],drop=0){
   const {F,lost,coveredBy}=x,counts=Uint16Array.from(coveredBy,s=>s.length),cov=new Uint8Array(lost.length),chosen=new Uint8Array(ts.length),out=[];let rem=lost.length;
   function add(t){if(chosen[t])return;chosen[t]=1;out.push(t);for(let q of coveredBy[t]){if(cov[q]++===0){rem--;for(let s of lost[q])counts[s]--;}}}
   for(let t of base)if(!F[t]&&random()>=drop)add(t);
   while(rem){let hi=0,at=-1,total=0;for(let t=0;t<counts.length;t++){if(!counts[t])continue;if(counts[t]>hi){hi=counts[t];at=t;total=1;}else if(counts[t]===hi&&random()<1/++total)at=t;}if(at<0)throw Error('uncovered');add(at);}
   // Strip redundant selected holes in a random order.
   for(let k=out.length-1;k>0;k--){let j=Math.floor(random()*(k+1));[out[k],out[j]]=[out[j],out[k]];}
   for(let t of out)if(coveredBy[t].every(q=>cov[q]>1)){chosen[t]=0;for(const q of coveredBy[t])cov[q]--;}
   return out.filter(t=>chosen[t]);
 }
 function candidate(rows,base,tries){const x=setup(rows);let best=cover(x,base,0);for(let t=0;t<tries;t++){let h=cover(x,t%4===0?[]:best,.12+.28*random());if(h.length<=best.length)best=h;}return best;}
 function validate(rows,holes){
   let a=rows.map(pc),h=new Set(holes);if(a.reduce((s,v)=>s+v)!==78||a.slice().sort((x,y)=>x-y).join()!=='4,5,5,5,5,5,5,5,5,5,5,6,6,6,6')throw Error('row sizes');
   if(rows.some((m,i)=>bit(m,i)||V.some(j=>bit(m,j)&&bit(rows[j],i))))throw Error('opposition');
   const x=setup(rows);if(h.size!==holes.length||holes.some(k=>x.F[k])||x.lost.some(q=>q.every(t=>!h.has(t))))throw Error('K4/holes');
   let E=ts.filter((_,i)=>!x.F[i]&&!h.has(i)).length;return {E,H:h.size,A:78,F:E-h.size,rows:rows.slice(),holes:[...h].map(i=>ts[i][3]).sort((a,b)=>a-b)};
 }
 function search(start,iterations,seedInput,onRecord){
   seed=seedInput|0;let rows=start.rows.slice(),holes=candidate(rows,start.holes.map(m=>id[m]),20),best=validate(rows,holes),past=0;
   for(let t=0;t<iterations;t++){
     const next=rows.slice(),x=V[Math.floor(random()*n)],out=V.filter(j=>bit(rows[x],j)),blank=V.filter(j=>j!==x&&!bit(rows[x],j)&&!bit(rows[j],x));
     if(!blank.length)continue;
     const y=pick(out),z=pick(blank);next[x]^=1<<y|1<<z;
     if(random()<.12){
       // A directed 3-cycle reversal preserves every row size and all pair occupancy.
       const v=V.filter(q=>q!==x&&q!==z&&bit(next[z],q)&&bit(next[q],x));if(v.length){let w=pick(v);next[x]^=1<<z|1<<w;next[z]^=1<<w|1<<x;next[w]^=1<<x|1<<z;}
     }
     const q=candidate(next,holes,6),diff=q.length-holes.length;
     const heat=.15+1.4*(1-(t%200)/200);
     if(diff<=0||random()<Math.exp(-diff/heat)){rows=next;holes=q;}
     if(q.length<best.H){best=validate(next,q);if(onRecord)onRecord(best,t);past=t;}
     if(t-past>700||t%500===499){rows=best.rows.slice();holes=best.holes.map(m=>id[m]);past=t;for(let k=0;k<5;k++)holes=candidate(rows,holes,16);}
   }return best;
 }
 return {search,validate,candidate,setup,id,ts};
}module.exports=explorer;
