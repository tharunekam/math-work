function extractResolution(physical,proof){
 const bit=i=>1n<<BigInt(i-1);
 const input=physical.map(p=>[p.row.filter(s=>s<0).reduce((m,s)=>m|bit(-s),0n),p.row.filter(s=>s>0).reduce((m,s)=>m|bit(s),0n)]);
 const clauses=input.slice(),memo=new Map(clauses.map((c,i)=>[c.join(':'),i])),parents=[];
 function merge(a,b,i){const A=clauses[a],B=clauses[b],k=bit(i),p=A[0]&B[1],m=B[0]&A[1];
  if((p|m)!==k||!!p===!!m)throw Error('Invalid resolution pivot');
  const C=[(A[0]|B[0])&~k,(A[1]|B[1])&~k],key=C.join(':');if(C[0]&C[1])throw Error('Tautological clause');
  if(memo.has(key))return memo.get(key);const index=clauses.length;memo.set(key,index);parents.push([a,b]);clauses.push(C);return index;
 }
 function recover(node){let id;if('clash' in node)id=node.clash;else{const a=recover(node.yes),b=recover(node.no),k=bit(node.split);
  if(!(clauses[a][1]&k))id=a;else if(!(clauses[b][0]&k))id=b;else id=merge(a,b,node.split);}
  for(let j=node.chain.length-1;j>=0;j--){const [reason,s]=node.chain[j];if(clauses[id][s>0?1:0]&bit(Math.abs(s)))id=merge(id,reason,Math.abs(s));}return id;
 }
 const last=recover(proof);if(clauses[last].some(Boolean))throw Error('Nonempty conclusion');
 const used=new Set;function mark(i){if(!used.has(i)){used.add(i);if(i>=input.length)for(const p of parents[i-input.length])mark(p);}}mark(last);
 const order=Array.from(used).sort((a,b)=>a-b),ids=new Map(order.map((v,k)=>[v,k]));
 return {base:order.filter(i=>i<input.length).map(i=>[physical[i].a,physical[i].d]),steps:order.filter(i=>i>=input.length).map(i=>parents[i-input.length].map(x=>ids.get(x))),last:ids.get(last)};
}
function verifyResolution(n,core,proof){
 const sites=new Set(core),clauses=[];
 for(const [a,d] of proof.base){if(a<1||d<1||a+3*d>2*n)throw Error('Invalid physical progression');let pos=0n,neg=0n;
  for(let k=0;k<4;k++){const x=a+k*d,i=Math.min(x,2*n+1-x);if(!sites.has(i))throw Error('Base outside obstruction');const b=1n<<BigInt(i-1);if(x<=n)neg|=b;else pos|=b;}
  if(pos&neg)throw Error('Contradictory physical literals');clauses.push([pos,neg]);}
 for(const [i,j] of proof.steps){let A=clauses[i],B=clauses[j];if(!A||!B)throw Error('Forward link');
  if(!(A[0]&B[1]))[A,B]=[B,A];const p=A[0]&B[1];if(!p||(p&(p-1n)))throw Error('Missing or ambiguous pivot');
  clauses.push([(A[0]^p)|B[0],A[1]|(B[1]^p)]);}
 if(!clauses[proof.last]||clauses[proof.last].some(Boolean))throw Error('Missing empty clause');
}
function reduceCover(n,b,cores){
 const bin=Array.from({length:n+1},()=>Array(b+1).fill(0));for(let i=0;i<=n;i++){bin[i][0]=1;for(let k=1;k<=b&&k<=i;k++)bin[i][k]=i===k?1:bin[i-1][k]+bin[i-1][k-1];}
 const total=bin[n][b],sets=[],back=Array.from({length:total},()=>[]),counts=new Uint32Array(cores.length);
 cores.forEach((core,j)=>{const S=new Set(core),rest=Array.from({length:n},(_,i)=>i).filter(i=>!S.has(i+1)),ids=[];
  function extend(i,k,index){if(k>b){ids.push(index);back[index].push(j);return;}for(let r=i;r<=rest.length-(b-k+1);r++)extend(r+1,k+1,index+bin[rest[r]][k]);}
  extend(0,1,0);sets.push(ids);counts[j]=ids.length;});
 const take=[],covered=new Uint8Array(total);let done=0;
 while(done<total){let best=0;for(let j=1;j<cores.length;j++)if(counts[j]>counts[best])best=j;if(!counts[best])throw Error('Hole cover incomplete');
  for(const h of sets[best])if(!covered[h]){covered[h]=1;done++;for(const j of back[h])counts[j]--;}take.push(cores[best]);}return take;
}
export {extractResolution,verifyResolution,reduceCover};
