// Independent integer replay of the residual A=3, B=2, W_J=15 relaxation.
const assert=(p,m)=>{if(!p)throw Error(m)};
const pts=Array.from({length:9},(_,i)=>{let x=Math.floor(i/3),y=i%3;return [x,y,(x+y)%3,(x-y+3)%3]});
const subsets=[];for(let i=0;i<512;i++)if(i.toString(2).replaceAll('0','').length===4)subsets.push(pts.filter((_,j)=>i>>j&1));
const triples=[];for(let a=0;a<=2;a++)for(let b=0;b<=2;b++)for(let c=0;c<=2;c++)if(a+b+c===3)triples.push([a,b,c]);
const choices=[];for(let a=0;a<=2;a++)for(let b=0;b<=2;b++)for(let c=0;c<=2;c++)if(a+b+c===4)choices.push([a,b,c]);
const stats={raw:0,weights:0,packing:0,old:0,large:0,new:0},hist={},types={};
for(let major=0;major<2;major++)for(let s=0;s<27;s++)for(let F=0;F<4;F++)for(const K of subsets){
 stats.raw++;
 const n=Array(12).fill(0);n[3*major+s%3]++;n[3*major+Math.floor(s/3)%3]++;n[3*(1-major)+Math.floor(s/9)]++;
 const cells=K.map(p=>p.map((d,t)=>3*t+d));
 const f=n.map((v,i)=>v+cells.filter(row=>row.includes(i)).length-1+Number(Math.floor(i/3)===F));
 if(f.some(v=>v<0)||cells.some(row=>row.reduce((a,i)=>a+n[i],0)===3))continue;
 stats.weights++;
 for(let color=0;color<15;color++){
  const a=n.slice(),b=Array(12).fill(0);cells.forEach((row,k)=>row.forEach(i=>(color>>k&1?a:b)[i]++));
  if(a.some((v,i)=>v>3||b[i]>3||(v*b[i]>0&&v+b[i]!==2)))continue;
  stats.packing++;
  const mixed=a.map((v,i)=>v*b[i]>0);
  if(mixed.some((v,i)=>v&&!f[i]))continue;
  let old=false,through=false,disjoint=false;
  for(let mask=0;mask<256;mask++){
   const omit=Array.from({length:4},(_,k)=>mask>>(2*k)&3);
   if(cells.some((row,k)=>mixed[row[omit[k]]]))continue;
   const m=n.slice();cells.forEach((row,k)=>row.forEach((i,t)=>{if(t!==omit[k])m[i]++}));
   const lo=m.map((v,i)=>mixed[i]?1:Math.max(v,Number(f[i]>0)));
   const hi=m.map((v,i)=>Math.min(i<6?2:1,mixed[i]?3:v+3-a[i]-b[i]));
   if(lo.some((v,i)=>v>hi[i]))continue;
   if([4,4,2,2].some((sz,t)=>lo.slice(3*t,3*t+3).reduce((x,y)=>x+y)>sz||hi.slice(3*t,3*t+3).reduce((x,y)=>x+y)<sz))continue;
   old=true;if(F>=2)break;
   for(const c of choices){
    if(c.some((v,d)=>v<lo[F*3+d]||v>hi[F*3+d]))continue;
    for(const z of triples){
     if(z.some((v,d)=>v>c[d]))continue;
     for(let rep=-1;rep<3;rep++){
      if(rep===-1?through:disjoint)continue;
      if(rep>=0&&(z[rep]!==1||f[3*F+rep]===0))continue;
      const good=z.every((v,d)=>{
       const i=3*F+d,J=mixed[i]?1:m[i];
       const used=3*(a[i]+b[i])-(mixed[i]?2:m[i])+(d===rep?1:3-v);
       return used+c[d]<=9&&(f[i]>0||J+v<=c[d]);
      });
      if(good){if(rep<0)through=true;else disjoint=true;}
     }
    }
   }
   if(through&&disjoint)break;
  }
  if(old){stats.old++;if(F<2)stats.large++;}
  if(through||disjoint){stats.new++;let k=[F,color.toString(2).replaceAll('0','').length].join(',');hist[k]=(hist[k]||0)+1;let z=Number(through)+2*Number(disjoint);types[z]=(types[z]||0)+1;}
 }
}
assert(JSON.stringify(stats)===JSON.stringify({raw:27216,weights:7380,packing:11592,old:5616,large:1692,new:1080}),JSON.stringify(stats));
assert(JSON.stringify(types)==='{"3":1080}',JSON.stringify(types));
assert(Object.keys(hist).length===6&&[0,1].every(t=>hist[t+',1']===216&&hist[t+',2']===144&&hist[t+',3']===180),JSON.stringify(hist));
console.log(JSON.stringify({stats,hist,types}));
