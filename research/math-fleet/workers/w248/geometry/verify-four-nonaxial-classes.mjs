// The finite exceptional sheet must avoid both coordinate axes.
const labels=[-2,-1,1,2],masks=[];
for (const x of labels) for(const y of labels) {
  let mask=0n;
  for(const [u,v] of [[x,y],[x-1,y],[x+1,y],[x,y-1],[x,y+1]])
    if(u!==0&&v!==0) mask|=1n<<BigInt(7*(u+3)+v+3);
  masks.push(mask);
}
const table=[0n];
let min=100;
for(let m=1;m<65536;m++){
 const bit=m&-m;
 const a=table[m-bit]|masks[31-Math.clz32(bit)];
 table.push(a);
 let k=0,h=0;
 for(let i=m;i;i&=i-1)k++;
 for(let i=a;i;i&=i-1n)h++;
 min=Math.min(min,h-2*k);
}
if(min!==0)throw Error('compact sheet');
const p=[[0,0],[0,1],[1,1],[1,0]],q=[[0,2],[2,1],[1,2],[2,0]];
if(new Set([...p,...q].map(x=>x.join(','))).size!==8)throw Error('phase multiplicity');
for(let i=0;i<4;i++)if((p[i][0]===q[i][0])===(p[i][1]===q[i][1]))throw Error('phase move');
console.log(JSON.stringify({nonemptySubsets:65535,minCornerSlack:min,distinctThreeCycleExternalTargets:4}));
