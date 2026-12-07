export function firstReleaseCensus(width,height,labels){
 const n=labels.length,byMin=[],all=labels.map(k=>[[k,k+1],[k+1,k]]),suffix=(groups,limit)=>{
  const a=Array(limit+1).fill(0);a[0]=1;
  for(const opts of groups)for(let z=limit;z>=0;z--){let v=0;for(const [,h]of opts)if(h<=z)v+=a[z-h];a[z]+=v;}
  return a;
 };
 const total=suffix(all.map(x=>x.filter(([w])=>w<=width)),height)[height];
 for(let m=1;m<=Math.min(width,Math.max(...labels)+1);m++){
  const end=[];for(let i=0;i<n;i++)for(const [w,h]of all[i])if(w===m)end.push([i,h]);
  let tested=0,accepted=0,classes=0,leaves=0;
  for(let v=1;v<2**end.length;v++){
   const used=new Set(end.filter((_,j)=>v>>j&1).map(x=>x[0])),d=end.filter((_,j)=>v>>j&1).reduce((s,a)=>s+a[1],0);
   const cap=height-d;if(cap<0)continue;
   const target=1n<<BigInt(d),mod=(target<<1n)-1n;let initial=1n;
   const critical=[],tail=[];
   for(let i=0;i<n;i++)if(!used.has(i)){
    const left=all[i].filter(([w,h])=>w>m&&w<=width&&h<=cap);
    const fill=all[i].filter(([w,h])=>w<=width-m&&h<=d).map(q=>q[1]);
    if(!fill.length)tail.push(left);else if(!left.length){let extension=initial;for(const h of fill)extension|=initial<<BigInt(h);initial=extension&mod;}
    else critical.push({left,fill});
   }
   const count=suffix(tail.concat(critical.map(q=>q.left)),cap)[cap];tested+=count;
   if(!count)continue;classes++;
   if(m===width||initial&target){accepted+=count;continue;}
   const suffixes=critical.map((_,i)=>suffix(tail.concat(critical.slice(i).map(q=>q.left)),cap));suffixes.push(suffix(tail,cap));
   function visit(j,remaining,possible){const ways=suffixes[j][remaining];if(!ways)return;
    if(possible&target){accepted+=ways;return;}if(j===critical.length){leaves++;return;}
    const c=critical[j];let next=possible;for(const h of c.fill)next|=possible<<BigInt(h);
    visit(j+1,remaining,next&mod);
    for(const [,h]of c.left)if(h<=remaining)visit(j+1,remaining-h,possible);
   }
   visit(0,cap,initial);
  }
  if(tested)byMin.push({m,tested,accepted,rejected:tested-accepted,classes,leaves});
 }
 if(total!==byMin.reduce((n,q)=>n+q.tested,0))throw Error("partition mismatch");
 return{width,height,total,accepted:byMin.reduce((n,q)=>n+q.accepted,0),byMin};
}
