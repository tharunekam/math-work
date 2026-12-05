function children(y) {
  const m=y.length;
  function step(s,i){return ((y[i]^((s>>1)|(s&1)))<<1)|(s>>1)}
  const b=[0,1,2,3];
  for(let i=m-1;i>=0;i--) for(let a=0;a<4;a++) b[a]=step(b[a],i);
  const seen=new Set(),ws=[];
  for(let a=0;a<4;a++){
    const orbit=[], map=[-1,-1,-1,-1]; let s=a;
    while(map[s]<0){map[s]=orbit.length;orbit.push(s);s=b[s];}
    const cyc=orbit.slice(map[s]);const tag=Math.min(...cyc);
    if(seen.has(tag))continue;seen.add(tag);
    const n=m*cyc.length,x=new Uint8Array(n);let c=tag;
    for(let j=n-1;j>=0;j--){x[j]=c>>1;c=step(c,j%m)}
    if(c!==tag)throw Error("cyclic state");
    for(let j=0;j<n;j++)if((x[(j+n-1)%n]^(x[j]|x[(j+1)%n]))!==y[j%m])throw Error("forward mismatch");
    ws.push(x);
  }return ws;
}

function cyclicRuns(w){
 const n=w.length,k=w.indexOf(0);
 if(k<0)return {kind:'black',ones:n,white:0};
 let len=0,twos=0,marks=[],markedRuns=[];
 for(let j=1;j<=n;j++){const i=(k+j)%n;if(w[i]){len++;continue;}
   if(len%3===1){marks.push(i);markedRuns.push(len)}if(len%3===2)twos++;
   len=0;
 }
 if(!marks.length)return {kind:twos%2?'swap':'split',twos};
 marks.sort((a,b)=>a-b);let biggest=0;
 for(let i=0;i<marks.length;i++)biggest=Math.max(biggest,i===0?marks[0]+n-marks.at(-1):marks[i]-marks[i-1]);
 return {kind:'unique',bad:marks.length,biggest,largestBadRun:Math.max(...markedRuns)};
}
const depth=process.argv[2]?Number(process.argv[2]):20000;
if(!(Number.isSafeInteger(depth)&&depth>=1))throw Error('positive integral depth required');
let level=[Uint8Array.of(1)],max=0,records=[],tot={unique:0,swap:0,split:0,black:0};
for(let t=1;t<=depth;t++){
 let next=[];
 for(const y of level){
  const s=cyclicRuns(y);tot[s.kind]++;
  if(s.kind==='unique'&&s.biggest>max){max=s.biggest;records.push([t,y.length,s.biggest,s.largestBadRun]);}
  if(t<depth)for(const x of children(y))next.push(x);
 }
 level=next;
}
process.stdout.write(JSON.stringify({depth,tot,max,records},null,2)+'\n');
