
const factors=[[1n,2n],[2n,3n],[1n,10n],[15n,28n],[3n,100n],[215n,232n],[408n,913n]];
const ps=factors.map(([x,y])=>x*x+y*y);
function convolution(a,b){return [a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1]]}
function pts(g,e,sparse,shift){
 let words=[];
 for(let w=0;w<2**g;w++){
  let bits=Array.from({length:g},(_,i)=>Math.floor(w/2**i)%2);
  if(sparse&&bits.reduce((a,b)=>a+b,0)!==Math.floor(g/2))continue;
  let tag=bits.slice();
  if(shift)tag.unshift(tag.pop());
  if(!sparse&&tag.every(x=>x===0))tag[0]=1;
  if(!sparse&&tag.every(x=>x===1))tag[0]=0;
  if(shift===2)tag.unshift(tag.pop());
  let z=[1n,0n],scale=1n;
  for(let i=0;i<g;i++){
   const [x,y]=factors[i];
   for(let k=0;k<e;k++)z=convolution(z,[x,bits[i]?-y:y]);
   if(tag[i])scale*=ps[i];
  }
  words.push({z:z.map(x=>x*scale),bits,tag,scale});
 }
 return words;
}
function norm(z){return z[0]**2n+z[1]**2n}
function replay(g,e,sparse,control){
 const A=pts(g,e,sparse,control?1:0),B=pts(g,e,sparse,control?2:0),palette=new Set(),col=Array.from({length:B.length},()=>new Set()),rowSizes=[];
 let ambiguous=0,decoded=0,boundary=0,checks=0;
 for(let i=0;i<A.length;i++){
  const row=new Set();
  for(let j=0;j<B.length;j++){
   const a=A[i],b=B[j],D=norm([a.z[0]+b.z[0],a.z[1]+b.z[1]]);
   row.add(D);col[j].add(D);palette.add(D);
   let good=true;
   for(let k=0;k<g;k++){
    const p=ps[k],av=a.tag[k],bv=b.tag[k],opp=a.bits[k]!==b.bits[k];
    const low=D%(p**BigInt(e))!==0n;
    if(low&&(!opp||D%(p**BigInt(av+bv))!==0n||D%(p**BigInt(av+bv+1))===0n))throw Error("valuation");
    if(opp&&!low){good=false;ambiguous++}
    if(opp&&Math.abs(av-bv)===e)boundary++;
    checks++;
   }
   if(good)decoded++;
  }
  rowSizes.push(row.size)
 }
 return {g,e,sparse,control,n:A.length,K:palette.size,minPin:[Math.min(...rowSizes),Math.min(...col.map(s=>s.size))],edges:A.length*B.length,checks,ambiguous,exactDecoded:decoded,boundary,radius2:[...A,...B].reduce((m,a)=>norm(a.z)>m?norm(a.z):m,0n).toString()};
}
function main(){let rows=[];for(let g=3;g<=7;g++)for(let e=1;e<=3;e++)for(let sparse of [true,false])for(let control of [false,true])rows.push(replay(g,e,sparse,control));return rows;}

console.log(JSON.stringify(main(),null,2));
