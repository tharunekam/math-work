function markedImprovement(k,w,budget,stopAfter=Infinity) {
 const n=k.n,star=k.triples.map(m=>(m&3)===3),open=[],baseClauses=new Map(),selected=new Uint8Array(w.length),selectedList=[],removed=new Uint8Array(w.length);
 const stats={budget,small:0,sets:0,pruned:0,covers:0,timed:false,positive:null};
 for(let a=0;a<w.length;a++)if(!w[a]){const bs=k.other[a].filter(s=>s.every(x=>w[x]));if(bs.length<=budget){open.push(a);baseClauses.set(a,bs);}}stats.small=open.length;
 function cover(sets,oldStar,oldOther,usedS,usedN) {
   stats.covers++;let pivot=null;
   for(const c of sets){if(c.some(i=>removed[i]))continue;const q=c.filter(i=>star[i]?usedS<oldStar:usedN<oldOther);
     if(!q.length)return null;if(!pivot||q.length<pivot.length)pivot=q;}
   if(!pivot)return [];
   for(const d of pivot){removed[d]=1;const u=cover(sets,oldStar,oldOther,usedS+Number(star[d]),usedN+Number(!star[d]));removed[d]=0;if(u)return [d,...u];}
   return null;
 }
 function explore(lo,h,starCount) {
   if(stats.timed||stats.positive)return;if(!h){stats.sets++;if(stats.sets>stopAfter){stats.timed=true;return;}if(starCount>budget)return;
     const clauses=[];for(const a of selectedList)for(const other of k.other[a])if(other.every(v=>w[v]||selected[v])){
       if(other.some(v=>selected[v]&&v<a))continue;
       const c=other.filter(i=>w[i]);if(!c.length){stats.pruned++;return;}clauses.push(c);}
     const R=cover(clauses,starCount,budget-starCount,0,0);if(!R)return;
     const inR=new Set(R);for(const kind of[false,true]){let need=(kind?starCount:budget-starCount)-R.filter(i=>star[i]===kind).length;for(let x=0;need&&x<w.length;x++)if(w[x]&&star[x]===kind&&!inR.has(x)){R.push(x);inR.add(x);need--;}if(need)throw Error('Cannot fill deletion');}
     const out=w.slice();for(const a of selectedList)out[a]=1;for(const d of R)out[d]=0;if(out.reduce((a,b)=>a+b,0)!==484||out.reduce((s,b,i)=>s+(star[i]?b:0),0)!==13||out.some((on,i)=>on&&k.other[i].some(t=>t.every(q=>out[q]))))throw Error('Failed physical improvement verification');
     stats.positive={insert:selectedList.slice(),erase:R};return;}
   for(let z=lo;z<=open.length-h;z++){const a=open[z];if(starCount+Number(star[a])>budget)continue;selected[a]=1;selectedList.push(a);explore(z+1,h-1,starCount+Number(star[a]));selectedList.pop();selected[a]=0;if(stats.timed||stats.positive)return;}
 }
 explore(0,budget+1,0);return stats;
}