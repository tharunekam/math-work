const rows = [];
let payload=1n, sums=1n;
for(let k=0;k<=250;k++){
  const x=4n**BigInt(k);
  if ((2n*x+1n)*payload>3n*x*sums) throw Error("retention");
  const cap=(sums+2n)/2n;
  if(3n*cap<payload) throw Error("capacity lower bound");
  if([0,1,2,5,20,100,250].includes(k)) rows.push({height:k,ratioMillionths:Number(1000000n*sums/payload),minRangeBitLength:cap.toString(2).length});
  const q=2n*x;
  sums*=2n*q-1n;payload*=2n*q;
}
let boxes=0,signatures=0;
for(let q0=1;q0<=8;q0++) for(let q1=1;q1<=8;q1++) for(let q2=1;q2<=8;q2++) {
  const q=[q0,q1,q2],n=q.reduce((a,b)=>a*b,1), vectors=[];
  for(let a=0;a<n;a++){
    let v=a;vectors.push(q.map(p=>{let d=v%p;v=Math.floor(v/p);return d;}));
  }
  const found=new Set();
  for(let i=0;i<n;i++) for(let j=i;j<n;j++) found.add(vectors[i].map((x,d)=>x+vectors[j][d]).join(","));
  if(found.size!==q.reduce((a,x)=>a*(2*x-1),1))throw Error("range sum cardinal");
  boxes++;signatures+=found.size;
}
const result={boxes,signatures,heightBound:250,rows};
console.log(JSON.stringify(result,null,2));
