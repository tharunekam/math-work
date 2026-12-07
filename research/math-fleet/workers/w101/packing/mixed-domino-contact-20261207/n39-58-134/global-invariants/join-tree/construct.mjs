export function joinTree(rowBank,labels,widths,side){
 const histogram=new Map();for(const mask of rowBank)histogram.set(mask,(histogram.get(mask)||0)+1);
 const bags=[...histogram.keys()],n=bags.length,occurrence=labels.map((_,i)=>bags.filter(mask=>(mask>>i)&1).length);
 const count=m=>{let q=0;for(let bits=m;bits;bits&=bits-1)q++;return q;};
 const selected=Array(n).fill(false),strength=Array(n).fill(-1),parent=Array(n).fill(-1),order=[];strength[0]=0;
 let reused=0;for(let k=0;k<n;k++){let i=-1;for(let j=0;j<n;j++)if(!selected[j]&&(i<0||strength[j]>strength[i]))i=j;
   selected[i]=true;order.push(i);reused+=strength[i];for(let j=0;j<n;j++)if(!selected[j]){const w=count(bags[i]&bags[j]);if(w>strength[j]){strength[j]=w;parent[j]=i;}}}
 const possible=occurrence.reduce((s,x)=>s+Math.max(x-1,0),0),defect=possible-reused;
 if(defect)return {defect,types:n,parent};
 const assignments=labels.map(()=>null);for(const b of order){const occupied=new Uint8Array(side);for(let i=0;i<labels.length;i++)if((bags[b]&(1<<i))&&assignments[i])for(const x of assignments[i]){if(occupied[x])throw Error('inherited conflict');occupied[x]=1;}
  let cursor=0;for(let i=0;i<labels.length;i++)if((bags[b]&(1<<i))&&!assignments[i]){const xs=[];while(xs.length<widths[i]){while(cursor<side&&occupied[cursor])cursor++;if(cursor>=side)throw Error('width overflow');occupied[cursor]=1;xs.push(cursor++);}assignments[i]=xs;}
  if(occupied.some(v=>v!==1))throw Error('bag did not cover the width');}
 const columns=Array(side).fill(0);for(let i=0;i<labels.length;i++)for(const x of assignments[i])columns[x]|=1<<i;
 return {defect,types:n,parent,columns};
}
