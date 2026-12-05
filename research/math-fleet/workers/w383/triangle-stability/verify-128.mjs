const first=[6,6,3,3,3,3,0,0,2,2,0,0,1,1,0,0];
const good=Array.from({length:5},(_,z)=>Array.from({length:7},(_,i)=>(((z+i)%5<3)?1:0)<<i).reduce((a,b)=>a+b,0));
const rank=[0,0,2,0,8,8,0,10,0,14,0,4,0,0,6,8,0,4,2,10,0,0,0,0,0,10,0,4,6,4,4,0,0,0,0,0,8,8,0,6,0,14,0,4,14,4,0,0,0,4,2,6,0,0,0,0,0,6,0,4,10,4,4,0];
function slack(x){
  const s=x&15,next=((x<<1)^(x|(x>>1)))&15;
  const w=4-(s&1)-((s>>1)&1)-((s>>2)&1)-((s>>3)&1);
  return first[next]-first[s]+4*w-1+(s&1)-6;
}
function checkLocal(){
  let zeros=0,maxSlack=0,maxRank=Math.max(...rank);
  for(let x=0;x<32;x++){let d=slack(x);if(d<0)throw Error('negative');maxSlack=Math.max(maxSlack,d);}
  for(let word=0;word<128;word++){
    const curr=(word>>1)&31,after=(word^((word>>1)|(word>>2)))&31;
    const d=slack(curr)+slack(after),bad=+!good.includes(word);
    if(4*bad+rank[word&63]>5*d+rank[word>>1])throw Error('charge');
    if(!d)zeros++;
  }
  return {windows:128,goodWords:good,zeroTwoStepEdges:zeros,maxSingleSlack:maxSlack,maxRank,rank};
}
function leftPrefix(h,limit){
 const m=(1n<<BigInt(h))-1n,allowed=new Set(good),seen=new Map();let t=0,x=1n;
 while(!seen.has(x)&&t<limit){seen.set(x,t++);x=((x<<2n)^((x<<1n)|x))&m;}
 if(!seen.has(x))throw Error('no cycle with stated limit');
 const s=seen.get(x),p=t-s,counts=[];
 for(let i=s;i<t;i++){
   let r=x,bad=0;for(let j=0;j<=h-7;j++){if(!allowed.has(Number(r&127n)))bad++;r>>=1n;}
   counts.push(bad);x=((x<<2n)^((x<<1n)|x))&m;
 }
 return {width:h,settles:s,period:p,minBad:Math.min(...counts),counts};
}
console.log(JSON.stringify({local:checkLocal(),prefix:[160,256,512,1024,2048,4096].map(h=>leftPrefix(h,60000))},null,2));
