function reflectedSearchWithCores(n,maxHoles,cores,prefix=[],stopAtOne=true,useReflection=true){
 const doubles=[];if(n!==45)throw Error("45 pairs required");
 const rows=[],seen=new Set(),D=new Set(doubles),inc=Array.from({length:n+1},()=>[]);
 if(D.size!==doubles.length||[...D].some(x=>x<1||x>n))throw Error("Double selection");
 for(let d=1;3*d<2*n;d++)for(let a=1;a+3*d<=2*n;a++){
   const signed=[a,a+d,a+2*d,a+3*d].map(x=>x<=n?x:x-2*n-1).filter(x=>!D.has(Math.abs(x)));
   if(signed.some(s=>signed.includes(-s)))continue;
   signed.sort((a,b)=>Math.abs(a)-Math.abs(b));const key=signed.join(',');
   if(seen.has(key))continue;seen.add(key);
   const id=rows.length;rows.push(signed);for(const s of signed)inc[Math.abs(s)].push(s>0?id+1:-id-1);
 }
 const val=new Int8Array(n+1),blocked=new Uint8Array(rows.length),left=Uint8Array.from(rows,r=>r.length);
 const pos=new Int16Array(n+1),neg=new Int16Array(n+1),score=new Int32Array(n+1);
 let contradictions=0,nodes=0,forced=0;const counts=Array(maxHoles+1).fill(0),found=[];
 function change(id,dir){
   if(blocked[id])return;const rem=left[id],row=rows[id];
   if(!rem){contradictions+=dir;return;}
   if(rem===1){for(let j=0;j<row.length;j++){const s=row[j],i=Math.abs(s);if(!val[i]){(s>0?pos:neg)[i]+=dir;return;}}throw Error("Missing literal");}
   const w=(rem===2?32:rem===3?4:1)*dir;
   for(let j=0;j<row.length;j++){const i=Math.abs(row[j]);if(!val[i])score[i]+=w;}
 }
 for(const p of D)val[p]=3;
 for(let id=0;id<rows.length;id++)change(id,1);
  const loBit=Array.from({length:n+1},(_,i)=>i>=1&&i<=23?1<<(i-1):0),hiBit=Array.from({length:n+1},(_,i)=>i>23?1<<(i-24):0);
 const coreLo=cores.map(c=>c.reduce((v,i)=>v|loBit[i],0)),coreHi=cores.map(c=>c.reduce((v,i)=>v|hiBit[i],0));
 const at=Array.from({length:n+1},()=>[]);cores.forEach((c,j)=>c.forEach(i=>at[i].push(j)));
 const nhit=new Uint8Array(cores.length),active=Int32Array.from(cores,(_,i)=>i),where=Int32Array.from(active);
 let nActive=cores.length,freeL=(1<<23)-1,freeH=(1<<22)-1;
 function updateHit(i,dir){for(const j of at[i]){if(dir>0){if(nhit[j]++===0){const k=where[j],end=active[--nActive];active[k]=end;where[end]=k;}}
  else if(--nhit[j]===0){where[j]=nActive;active[nActive++]=j;}}}
 function possible(rem){if(!nActive||rem>2)return true;if(!rem)return false;
  let l=freeL,h=freeH;for(let z=0;z<nActive;z++){const c=active[z];l&=coreLo[c];h&=coreHi[c];if(!(l|h))break;}
  if(l||h)return true;if(rem===1)return false;
  const first=active[0];let sl=freeL&coreLo[first],sh=freeH&coreHi[first];
  while(sl||sh){const bl=sl&-sl,bh=bl?0:sh&-sh;if(bl)sl^=bl;else sh^=bh;let a=freeL,b=freeH;
   for(let z=0;z<nActive;z++){const c=active[z];if((coreLo[c]&bl)||(coreHi[c]&bh))continue;a&=coreLo[c];b&=coreHi[c];if(!(a|b))break;}
   if(a||b)return true;}return false;
 }
function flip(i,v,dir){
 if(v===2)updateHit(i,dir);freeL^=loBit[i];freeH^=hiBit[i];
   const ar=inc[i];for(let j=0;j<ar.length;j++){const s=ar[j],id=Math.abs(s)-1;change(id,-1);left[id]-=dir;if((s>0?1:-1)!==v)blocked[id]+=dir;}
   val[i]=dir>0?v:0;
   for(let j=0;j<ar.length;j++)change(Math.abs(ar[j])-1,1);
 }
 function go(holes,free,oriented){
   nodes++;if(contradictions||!possible(maxHoles-holes))return false;
   if(!free){counts[holes]++;if(found.length<6){const s=[];for(let i=1;i<=n;i++){if(val[i]===3||val[i]===1)s.push(i);if(val[i]===3||val[i]===-1)s.push(2*n+1-i);}found.push(s.sort((a,b)=>a-b));}return true;}
   let must=0,required=0,best=0,bscore=-1;
   for(let i=1;i<=n;i++)if(!val[i]){if(pos[i]&&neg[i]){must=i;if(++required>maxHoles-holes)return false;}
     else{const sc=(pos[i]+neg[i])*10000+score[i];if(sc>bscore){bscore=sc;best=i;}}}
   if(must){forced++;flip(must,2,1);const yes=go(holes+1,free-1,oriented);flip(must,2,-1);return yes;}
   let yes=false;
   if(!pos[best]){flip(best,1,1);yes=go(holes,free-1,oriented+1);flip(best,1,-1);if(yes&&stopAtOne)return true;}
   if(!neg[best]&&(!useReflection||oriented)){flip(best,-1,1);yes=go(holes,free-1,oriented+1)||yes;flip(best,-1,-1);if(yes&&stopAtOne)return true;}
   if(holes<maxHoles){flip(best,2,1);yes=go(holes+1,free-1,oriented)||yes;flip(best,2,-1);}
   return yes;
 }
 let holes=0,oriented=0;for(const [i,v]of prefix){if(i<1||i>n||val[i]||![-1,1,2].includes(v))throw Error("Invalid prefix");flip(i,v,1);if(v===2)holes++;else oriented++;}
 if(holes<=maxHoles)go(holes,n-D.size-prefix.length,oriented);
 return {n,doubles,maxHoles,prefix,useReflection,clauses:rows.length,nodes,forced,counts,found};
}

function prefixes(){
 const choice=[1,-1,2],out=[];
 for(const a of choice)for(const b of choice)for(const c of choice)for(const d of choice){const values=[a,b,c,d];if(values.find(v=>v!==2)===-1)continue;
 out.push(values.map((v,i)=>[[23,33,12,39][i],v]));}return out;
}
export {reflectedSearchWithCores,prefixes};
