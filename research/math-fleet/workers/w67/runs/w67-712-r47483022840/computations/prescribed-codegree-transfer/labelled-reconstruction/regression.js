"use strict";
function exhaust(m){
 const n=m+2,pairs=[],triples=[],q=[];for(let a=0;a<m;a++)for(let b=a+1;b<m;b++){pairs.push((1<<a)|(1<<b));for(let c=b+1;c<m;c++)triples.push((1<<a)|(1<<b)|(1<<c));}
 const full=(1<<m)-1,pid=new Map(pairs.map((x,i)=>[x,i])),tid=new Map(triples.map((x,i)=>[x,i])),faces=triples.map(t=>pairs.filter(p=>(p&t)===p).map(p=>pid.get(p)));
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){const t=(i,j,k)=>1<<i|1<<j|1<<k;q.push([t(a,b,c),t(a,b,d),t(a,c,d),t(b,c,d)]);}
 const ordinarySafe=new Uint8Array(1<<triples.length),byCoreSize={},any=new Uint32Array(1<<triples.length);for(let mask=0;mask<ordinarySafe.length;mask++){
  let yes=true;for(let T=1;T<=full;T++)if(T.toString(2).replace(/0/g,"").length===4&&triples.every((p,i)=>(p&T)!==p||(mask>>i&1))){yes=false;break;}ordinarySafe[mask]=yes;}
 let tested=0,good=0;const set=new Uint8Array(1<<n),covered=pairs.length;
 for(let i=0;i<m;i++)set[3|1<<(i+2)]=1;
 for(let c=0;c<1<<covered;c++){for(let j=0;j<pairs.length;j++){const side=(c>>j)&1,p=pairs[j]<<2;set[p|1]=side;set[p|2]=1-side;}
  let monochrome=0;for(let j=0;j<triples.length;j++){const f=faces[j],colour=(c>>f[0])&1;if(f.every(k=>((c>>k)&1)===colour))monochrome|=1<<j;}
  for(let old=0;old<ordinarySafe.length;old++){
   tested++;for(let j=0;j<triples.length;j++)set[triples[j]<<2]=(old>>j)&1;
   let safe=true;for(const [a,b,c,d] of q)if(set[a]&&set[b]&&set[c]&&set[d]){safe=false;break;}
   if(safe!==Boolean(ordinarySafe[old]&&!(old&monochrome)))throw Error("combinatorial equivalence mismatch");
   if(safe){any[old]++;good++;}}}
 for(let i=0;i<any.length;i++){if(!ordinarySafe[i])continue;const d=i.toString(2).replace(/0/g,"").length;if(!byCoreSize[d])byCoreSize[d]={ordinaryFamilies:0,colourableFamilies:0,colourings:0};const v=byCoreSize[d];v.ordinaryFamilies++;if(any[i])v.colourableFamilies++;v.colourings+=any[i];}
 return {oldOrder:m,fullOrder:n,pairs:covered,labelledFullStarFamilies:tested,tetrahedronFree:good,fourSets:q.length,byCoreSize};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify([2,3,4,5].map(exhaust),null,2));
