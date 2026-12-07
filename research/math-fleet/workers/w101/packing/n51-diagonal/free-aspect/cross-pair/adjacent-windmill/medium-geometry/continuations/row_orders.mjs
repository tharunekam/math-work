/** Unrank an oriented bottom-row inventory in exactly the W101 raw
 * eventsFrom order: increasing raw labels, with the largest tile's short
 * width fixed by global transposition. The coordinate orders remain free. */
function bottomAt(side,labels,rank) {
 const ks=labels.slice().sort((a,b)=>a-b),n=ks.length,largest=ks[n-1],
   counts=Array.from({length:n+1},()=>new Float64Array(side+1));counts[n][0]=1;
 for(let i=n-1;i>=0;i--)for(let g=0;g<=side;g++){
   counts[i][g]=counts[i+1][g];for(const w of ks[i]===largest?[ks[i]]:[ks[i],ks[i]+1])
     if(w<=g)counts[i][g]+=counts[i+1][g-w];}
 const total=counts[0][side];if(!Number.isSafeInteger(rank)||rank<0||rank>=total)return {total,row:null};
 let left=side,start=0;const row=[];
 while(left){let picked=false;for(let i=start;i<n&&!picked;i++)for(const w of ks[i]===largest?[ks[i]]:[ks[i],ks[i]+1]){
   if(w>left)continue;const count=counts[i+1][left-w];if(rank>=count){rank-=count;continue;}
   row.push([ks[i],w,2*ks[i]+1-w]);left-=w;start=i+1;picked=true;break;
 }if(!picked)throw Error('Unrank failed');}
 return {total,row};
}
/** Try all left-to-right orders, modulo reflection, of one oriented row.
 * A rectangle ending below its two neighbors can only open a gap whose
 * width is obtainable from unused labels. Test every interface height
 * before the exact skyline continuation. */
function rowOrders(side,labels,row,edgeExtension,{orderLimit=Infinity,nodeLimit=3500,depth=side}={}) {
 const remaining=labels.filter(k=>!row.some(r=>r[0]===k)),max=(2n<<BigInt(side))-1n;
 let attain=1n;for(const k of remaining)attain=(attain|attain<<BigInt(k)|attain<<BigInt(k+1))&max;
 const possible=w=>Boolean(attain&(1n<<BigInt(w))),heights=[...new Set(row.map(p=>p[2]))].sort((a,b)=>a-b).slice(0,-1);
 let tested=0,filtered=0,partial=0,states=0,deepest=0,hit=null,capped=false;const used=new Uint8Array(row.length),seq=[];
 function gaps(final) {
   for(const h of heights){let width=0,inGap=false;
     for(const p of seq){if(p[2]<=h){width+=p[1];inGap=true;}
       else if(inGap){if(!possible(width))return false;inGap=false;width=0;}}
     if(final&&inGap&&!possible(width))return false;
   }return true;
 }
 function dfs(){
   if(seq.length===row.length){
     if(row.length>1&&seq[0][0]>seq.at(-1)[0])return;
     if(tested>=orderLimit){capped=true;return;}tested++;
     if(!gaps(true)){filtered++;return;}
     let x=0;const edge=seq.map(([k,w,h])=>{const p=[k,x,0,w,h];x+=w;return p;});
     const r=edgeExtension(side,edge,labels,depth,{limit:nodeLimit});states+=r.nodes;deepest=Math.max(deepest,r.best);
     if(r.status==='extension')hit=[...edge,...r.solution];else if(r.status==='partial')partial++;return;
   }
   for(let i=0;i<row.length;i++)if(!used[i]){
     used[i]=1;seq.push(row[i]);if(gaps(false))dfs();else filtered++;
     seq.pop();used[i]=0;if(hit||capped)return;
   }
 }
 dfs();return {status:hit?'witness':partial||capped?'partial':'excluded',depth,deepest,tested,filtered,partial,states,hit};
}
export {bottomAt,rowOrders};