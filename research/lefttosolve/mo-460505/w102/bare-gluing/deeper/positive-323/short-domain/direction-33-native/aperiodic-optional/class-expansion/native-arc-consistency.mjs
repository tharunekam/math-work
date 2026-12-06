// Signed projective 3-spaces in F3^7 for the 36 compulsory native supports.
// A physical plane can satisfy more than one support if its signed table is identical.
export function prepareNativeGeometry(g,rows) {
 const {rep,add,sub}=g, vectorIds=new Map(), spaces=[], model=new Map();
 for(const row of rows){
   const axes=Array.from(row.space).sort((a,b)=>a-b), key=axes.join(',');
   if(axes.length!==13||new Set(axes).size!==13)throw Error('Invalid vector plane');
   let vid=vectorIds.get(key);if(vid===undefined){vid=spaces.length;vectorIds.set(key,vid);spaces.push(axes);}
   const shorts=row.cells.filter(([,t])=>t===0).map(([a])=>a), shortSet=new Set(shorts), forbidden=new Set();
   if(shorts.length!==4||row.cells.length!==13||row.cells.some(([d])=>!axes.includes(d)))throw Error('Invalid native table');
   for(let i=1;i<4;i++)for(let j=0;j<i;j++){forbidden.add(rep[add(shorts[i],shorts[j])]);forbidden.add(rep[sub(shorts[i],shorts[j])]);}
   const matrix=Array.from(row.cells).sort((a,b)=>a[0]-b[0]).map(p=>p.join(',')).join(';');
   model.set(row,{vid,shorts,shortSet,forbidden,matrix});
 }
 const V=spaces.length,meet=new Int16Array(V*V).fill(-2);
 function intersection(i,j){
   if(i===j)return -3;
   const u=Math.min(i,j)*V+Math.max(i,j);if(meet[u]!==-2)return meet[u];
   const a=spaces[i],b=spaces[j];let x=0,y=0,common=0;
   while(x<a.length&&y<b.length){
     if(a[x]===b[y]){if(common){common=-1;break;}common=a[x];x++;y++;}
     else if(a[x]<b[y])x++;else y++;
   }
   return meet[u]=common;
 }
 return {model,intersection};
}

// Each step deletes an option on one compulsory support only when every option
// then remaining on some other compulsory support is incompatible.
export function arcCensus(g,prepared,bank,primary,secondary,restricted=null) {
 const {N,rep,add,sub}=g,{model,intersection}=prepared;
 const mandatory=[primary,secondary],axis=new Set([1,...mandatory.flat().filter(r=>r[1]===0).map(r=>r[0])]);
 const badWithRoot=new Uint8Array(N*N);
 for(const x of axis)for(let y=1;y<N;y++)if(rep[y]===y&&x!==y){
   badWithRoot[N*y+rep[add(x,y)]]=1;badWithRoot[N*y+rep[sub(x,y)]]=1;
 }
 function compatible(x,y){
   const m=intersection(x.vid,y.vid);if(m===-3)return x.matrix===y.matrix;
   if(m<0||(m>0&&(!x.shortSet.has(m)||!y.shortSet.has(m))))return false;
   for(const d of x.shorts)if(y.forbidden.has(d))return false;
   for(const d of y.shorts)if(x.forbidden.has(d))return false;
   for(const a of x.shorts)for(const b of y.shorts)if(badWithRoot[N*a+b])return false;
   return true;
 }
 const key=H=>H.slice().sort((a,b)=>a[0]-b[0]).map(v=>v.join(',')).join(';');
 const fixed=mandatory.map(H=>{const q=key(H),z=bank.find(r=>model.get(r).matrix===q);if(!z)throw Error('Fixed root absent from live native table');return model.get(z);});
 const B=Array.from({length:36},()=>[]);let n=0;
 for(const r of bank){if(restricted&&!restricted[r.support].has(r.id))continue;n++;
   const x=model.get(r);if(fixed.every(y=>compatible(x,y)))B[r.support].push(r);}
 const afterFixed=B.map(v=>v.length),rounds=[];let domains=B;
 for(;;){
   const order=domains.map((x,i)=>[x.length,i]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]).map(x=>x[1]);
   if(!domains[order[0]].length)break;
   const drop=[],next=Array.from({length:36},()=>[]);
   for(let i=0;i<36;i++)for(const r of domains[i]){
     const x=model.get(r),j=order.find(j=>i!==j&&!domains[j].some(t=>compatible(x,model.get(t))));
     if(j===undefined)next[i].push(r);else drop.push([i,r.id,j]);
   }
   if(!drop.length)break;
   rounds.push(drop);domains=next;
 }
 return {input:n,after_fixed:afterFixed,rounds,remaining:domains.map(x=>x.map(r=>r.id)),
   empty_supports:domains.flatMap((x,i)=>x.length?[]:[i])};
}
