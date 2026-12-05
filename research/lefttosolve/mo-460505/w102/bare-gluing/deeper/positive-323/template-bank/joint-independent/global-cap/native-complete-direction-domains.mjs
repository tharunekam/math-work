export function allPhysicalSignedCells(g, physical) {
 const {N,F,add,sub,rep}=g,mask=new Uint8Array(Math.ceil(N*N/8)),example=new Map();
 function mark(d,t){const k=N*d+t;mask[k>>3]|=1<<(k&7);}
 let comparisons=0;
 for(let f=0;f<F;f++){
   if(f===2)continue;const p=[],e=[];for(let x=0;x<N;x++){const v=physical[N*f+x];if(v===1)p.push(x);else if(v===2)e.push(x);}
   for(let j=1;j<p.length;j++)for(let i=0;i<j;i++){
     const x=p[i],y=p[j],sum=add(x,y),d=rep[sub(x,y)];
     for(const z of e){const t=add(sum,z);mark(d,t);mark(rep[sub(x,z)],t);mark(rep[sub(y,z)],t);comparisons++;}
   }
 }
 return {mask,comparisons};
}

export function directionDomains(g,catalogue,rowSets,root,absolute,conditional) {
 const {N,add,sub,rep,opp}=g,axes=Array.from({length:N},(_,d)=>d).filter(d=>d&&rep[d]===d),blocked=(m,d,t)=>!!(m[(N*d+t)>>3]&(1<<((N*d+t)&7))),
 bit=(s,d,t)=>rowMasks[s].has(N*d+t),owner=new Int16Array(N).fill(-1),known=new Int16Array(g.D),links=[[38,85],[119,1310],[314,1260],[423,460],[870,884]],newNonshort=new Uint8Array(N),
 available=rowSets.map(x=>x.slice()),prescribed=[],passRecords=[];
 const point=(i,s)=>3*catalogue.rows[i].reduce((k,x)=>3*k+x,0)+(catalogue.phases[i]+s)%3;
 for(const [s,[i,j,k]]of catalogue.specification.entries()){const x=point(i,0),y=point(j,0),z=point(k,1),d=[rep[sub(x,y)],rep[sub(y,z)],rep[sub(z,x)],rep[add(add(x,y),z)]];for(const a of d){if(owner[a]>=0)throw Error('overlapping obligatory bases');owner[a]=s;newNonshort[a]=1;}}
 for(const [d,t] of root.cells)known[d]=known[opp[d]]=t;
 const original=new Int16Array(known),sumsFor=(d,t)=>t?[d,rep[add(d,t)],rep[sub(d,t)]]:[d];
 let rowMasks,possible,counts,changed;
 for(let pass=0;pass<64;pass++){
  changed=false;const shorts=axes.filter(d=>known[d]===0),forbidShort=new Uint8Array(newNonshort);
  for(const d of axes)if(known[d]>0||blocked(absolute,d,0)||blocked(conditional,d,0))forbidShort[d]=1;
  for(let j=1;j<shorts.length;j++)for(let i=0;i<j;i++){forbidShort[rep[add(shorts[i],shorts[j])]]=1;forbidShort[rep[sub(shorts[i],shorts[j])]]=1;}
  const forcing=[];for(const [a,b] of links){if(forbidShort[a]||forbidShort[b])forbidShort[a]=forbidShort[b]=1;if(known[a]===0&&known[b]!==0)forcing.push([b,0,'equivalent short']);if(known[b]===0&&known[a]!==0)forcing.push([a,0,'equivalent short']);}
  for(const d of shorts)if(forbidShort[d])return {conflict:{reason:'mandatory short is exterior to the cap',d},passes:passRecords};
  rowMasks=available.map(rs=>new Set(rs.flatMap(r=>r.cells.map(([d,t])=>N*d+t))));possible=new Uint8Array(absolute.length);counts=new Uint16Array(N);
  function why(d,t){
   if(t===d||t===opp[d])return 'repeated point';if(!t&&forbidShort[d])return 'short forbidden';if(t&&known[rep[t]]===0)return 'hole known short';
   const a=sumsFor(d,t);
   for(const q of a){if(known[q]>=0&&known[q]!==t)return 'prescribed signed arm';if(blocked(absolute,q,t))return 'absolute signed exclusion';if(blocked(conditional,q,t))return 'physical positive pair and exterior';}
   if(t){let host=-1;for(const v of [...a,rep[t]]){const u=owner[v];if(u<0)continue;if(host>=0&&host!==u)return 'two different compulsory hosts';host=u;}
     if(host>=0&&!bit(host,d,t))return 'no compatible native support row';}
   return '';
  }
  const min=[],zeros=[];for(const d of axes){let sole=-1;for(let t=0;t<N;t++){
    if(why(d,t))continue;const k=N*d+t;possible[k>>3]|=1<<(k&7);counts[d]++;sole=t;
   }if(!counts[d]){const hist={};for(let t=0;t<N;t++){const key=why(d,t);hist[key]=(hist[key]||0)+1;}return {conflict:{reason:'empty signed pencil',d,cause_counts:hist},passes:passRecords};}
   if(known[d]<0&&counts[d]===1)forcing.push([d,sole,'only signed shape']);if(known[d]<0)min.push([d,counts[d]]);
   if(!blocked(possible,d,0)&&!newNonshort[d])zeros.push(d);
  }
  for(const d of zeros){newNonshort[d]=1;changed=true;}
  for(const [d,t,reason]of forcing){for(const q of sumsFor(d,t)){if(known[q]>=0&&known[q]!==t)return {conflict:{reason:'opposite forced sums',d:q,a:known[q],b:t},passes:passRecords};if(known[q]<0){known[q]=known[opp[q]]=t;prescribed.push([q,t,reason]);changed=true;}}}
  const pruned=[];for(let s=0;s<36;s++){const before=available[s].length;available[s]=available[s].filter(r=>r.cells.every(([d,t])=>blocked(possible,d,t)));if(available[s].length<before){changed=true;pruned.push([s,before,available[s].length]);}if(!available[s].length)return {conflict:{reason:'empty mandatory native support',s},passes:passRecords};}
  min.sort((a,b)=>a[1]-b[1]||a[0]-b[0]);passRecords.push({pass:pass+1,new_nonshorts:zeros.length,forced:forcing,native_domains_tightened:pruned,least_open:min.slice(0,15)});
  if(!changed)return {passes:passRecords,all_forced:prescribed,initial_fixed:axes.filter(d=>original[d]>=0).length,counts:axes.map(d=>[d,counts[d]]),possible,remaining_native_rows:available.map(r=>r.length)};
 }
 throw Error('signed domain closure did not reach the configured finite bound');
}
