// Beyond the raw catalogue's largest label 2h, all larger pairs must
// belong to positively realized integral dilates of domino-square templates.
// Enumerate every disjoint cover of their high scales. The callback then
// packs the remaining raw pieces, including any lower domino templates.
export function highDominoCovers(families, h) {
 const dedup=new Map();for(const f of families){const ks=f.ks.slice().sort((a,b)=>a-b);dedup.set(ks.join(","),ks);}
 const rows=[...dedup.values()],largest=Math.max(...rows.map(q=>q.at(-1))),limit=2*Math.max(h,largest);
 if(h<1||rows.some(a=>a.at(-1)<2||a[0]<1||new Set(a).size!==a.length))throw Error("Invalid template bound");
 const earliest=new Uint32Array(limit+1);earliest.fill(0xffffffff);
 for(const labels of rows){const k=labels.at(-1);for(let t=1;t*k<=limit;t++)for(const u of labels)earliest[t*u]=Math.min(earliest[t*u],t*k);}
 let required=0;const possible=[];
 for(let m=h+1;m<=limit;m++){required=Math.max(required,earliest[m]);if(required<=m)possible.push(m);}
 const low=(1n<<BigInt(h))-1n,rootRows=new Map(),lowBoards=new Map();
 function raw(bits){let m=0n;for(let r=bits,i=0;r;r>>=1n,i++)if(r&1n)m|=3n<<BigInt(2*i);return m;}
 for(const labels of rows){const hi=labels.at(-1);for(let t=1;t*hi<=(possible.at(-1)??h);t++){
  const bits=labels.reduce((z,u)=>z|(1n<<BigInt(t*u-1)),0n);
  if(!(bits&~low))lowBoards.set(raw(bits).toString(16),[labels,t]);
  else rootRows.set(bits,{bits,highest:t*hi,primitive:labels,t});
 }}
 const byM=[];
 for(const m of possible){
  const end=(1n<<BigInt(m))-1n,high=end^low,eligible=[...rootRows.values()].filter(r=>r.highest<=m);
  const col=Array.from({length:m},()=>[]);for(let i=0;i<eligible.length;i++)for(let r=eligible[i].bits>>BigInt(h),k=h;r;r>>=1n,k++)if(r&1n)col[k].push(i);
  const path=[],residuals=new Map();let nodes=0;
  function visit(need,used){
   nodes++;
   if(!need){const left=raw((end^used)&low).toString(16);if(!residuals.has(left))residuals.set(left,path.slice());return;}
   let opts=null;
   for(let bits=need>>BigInt(h),k=h;bits;bits>>=1n,k++)if(bits&1n){
    const options=col[k].filter(i=>!(eligible[i].bits&used));
    if(!options.length)return;if(!opts||options.length<opts.length)opts=options;
   }
   for(const i of opts){const r=eligible[i];path.push([r.primitive,r.t]);visit(need&~r.bits,used|r.bits);path.pop();}
  }
  visit(high,0n);byM.push({m,eligible:eligible.length,nodes,residues:[...residuals]});
 }
 return {h,largest,limit,allIndividualHighScales:possible,lowBoards:[...lowBoards],byM};
}
