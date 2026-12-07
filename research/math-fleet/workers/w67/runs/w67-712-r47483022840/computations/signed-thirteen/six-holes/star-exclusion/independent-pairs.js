function independentThirteenPairBox(entry){
 const n=13,all=8191,pairs=[],pos=Array.from({length:n},()=>Array(n));
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++){pos[u][v]=pos[v][u]=pairs.length;pairs.push([u,v]);}
 const size=Array(8192).fill(0);for(let i=1;i<=all;i++)size[i]=1+size[i&(i-1)];
 const holes=Array.from({length:entry.hole_count??5},(_,k)=>entry.signatures.reduce((m,x,u)=>m|((x>>k&1)<<u),0));
 const degrees=Array.from({length:n},(_,u)=>u<entry.special_count?40-entry.special_count:37);
 const ph=pairs.map(([u,v])=>holes.filter(mask=>(mask>>u&1)&&(mask>>v&1)).length);
 const cap=(k,h)=>{
  const c=k*(k-1)*(k-2)/6;
  let unrestricted;
  if(k<=2)unrestricted=0;
  else if(k<=6)unrestricted=[0,0,0,1,3,7,14][k];
  else if(k===7)unrestricted=h===0?22:23;
  else if(k===8)unrestricted=[34,35,36][Math.min(h,2)];
  else if(k===9)unrestricted=Math.min(48+2*h,54);
  else if(k===10)unrestricted=Math.min(66+2*h,[67,69,70,72,74,74,75][Math.min(h,6)]);
  else if(k===11)unrestricted=Math.min(90+2*h,[92,93,95,96,98,100,100,101,101,102][Math.min(h,9)]);
  else if(k===12){
   const candidates=[136,124+h,120+2*h];
   if(h===1)candidates.push(123);
   if(h===2)candidates.push(125);
   if(h===3)candidates.push(126);
   if(h<=7)candidates.push(131);
   if(h<=9)candidates.push(132);
   if(h<=11)candidates.push(134);
   unrestricted=Math.min(...candidates);
  }else throw Error("unsupported cap");
  return Math.min(c-h,unrestricted);
 };
 const rows=[];
 for(let v=0;v<n;v++)rows.push({name:"vertex "+v,coordinates:pairs.flatMap(([a,b],i)=>a===v||b===v?[i]:[]),lower:2*degrees[v],upper:2*degrees[v]});
 for(let m=all;m>0;m--){
  const k=size[m];if(k<2||k>6)continue;
  const s=degrees.reduce((sum,d,v)=>sum+((m>>v&1)?d:0),0);
  const inside=holes.filter(h=>(h&m)===h).length,out=holes.filter(h=>(h&m)===0).length;
  rows.push({name:"subset "+m,coordinates:pairs.flatMap(([a,b],i)=>(m>>a&1)&&(m>>b&1)?[i]:[]),lower:s-161-inside-out,upper:s-161+cap(k,inside)-inside+cap(n-k,out)-out});
 }
 let lo=ph.map(h=>-h),hi=ph.map(h=>11-2*h),passes=0;
 const tight=degrees.map((r,v)=>r-holes.filter(h=>h>>v&1).length===35);
 const sigma=degrees.map((r,v)=>r-holes.filter(h=>h>>v&1).length-35);
 for(let k=0;k<pairs.length;k++){
  const [a,b]=pairs[k];
  if(tight[a]||tight[b]){
   const x=5+sigma[tight[a]?b:a]+ph[k];
   lo[k]=x;hi[k]=x;
  }
 }
 for(;;){
  passes++;const newLo=lo.slice(),newHi=hi.slice();
  for(let r=rows.length-1;r>=0;r--){
   const row=rows[r];let lowerTotal=0,upperTotal=0;
   for(const i of row.coordinates){lowerTotal+=lo[i];upperTotal+=hi[i];}
   if(lowerTotal>row.upper||upperTotal<row.lower)return {excluded:true,reason:row.name,lowerTotal,upperTotal,bound:[row.lower,row.upper],passes};
   for(const i of row.coordinates){
    newLo[i]=Math.max(newLo[i],row.lower-upperTotal+hi[i]);
    newHi[i]=Math.min(newHi[i],row.upper-lowerTotal+lo[i]);
   }
  }
  const invalid=newLo.findIndex((x,i)=>x>newHi[i]);if(invalid>=0)return {excluded:true,coordinate:invalid,lo:newLo[invalid],hi:newHi[invalid],passes};
  if(newLo.every((x,i)=>x===lo[i]&&newHi[i]===hi[i]))break;
  lo=newLo;hi=newHi;
 }
 return {excluded:false,lo,hi,pairs,pos,ph,holes,degrees,cap,size,passes};
}
module.exports=independentThirteenPairBox;
