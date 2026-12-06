// Start the western half with its first nonzero cell. Retain every row
// reachable under every sequence of later eastern driving bits. An
// all-white delay before ignition does not change these width classes.
const upper=Number(typeof process==="undefined"?86:process.argv[2]||86);
const tick=(b,x)=>(x>>1n)^(x|((x<<1n)+BigInt(b)));
const push=(s,x)=>{s.add(tick(0,x));s.add(tick(1,x))};
const spans=[];
let states=new Set([1n]), examined=0;
for(let n=1;n<=upper;n++){
 let bound=[-1,-1],maximizers=[[],[]],frequency=[{},{}];
 for(const x of states){
  if(x<(1n<<BigInt(n-1))||x>=(1n<<BigInt(n)))throw Error("width");
  let done=0,z=x;
  for(let t=0;done!==3;t++){
   if(t>4096)throw Error("unresolved");
   const phase=t%2;
   if(!(done&(1<<phase)) && !(z&1n)){
    done|=1<<phase;
    frequency[phase][t]=(frequency[phase][t]||0)+1;
    if(t>bound[phase]){bound[phase]=t;maximizers[phase]=[]}
    if(t===bound[phase])maximizers[phase].push("0x"+x.toString(16));
   }
   z=tick(0,z)
  }
 }
 for(let phase=0;phase<2;phase++)for(const s of maximizers[phase]){
  let x=BigInt(s);
  for(let t=0;t<=bound[phase];t++){
   const wall=Number((t&1)===phase);
   const hit=!!wall && !(x&1n);
   if(hit!==(t===bound[phase]))throw Error("independent physical phase");
   x=tick(wall,x);
  }
 }
 spans.push({n,count:states.size,bound,maximizers,frequency});examined+=states.size;
 if(n===upper)break;
 const next=new Set;for(const x of states)push(next,x);states=next;
}
console.log(JSON.stringify({upper,examined,description:"Each numerical class consists of exactly the width-n western starts obtainable under arbitrary temporal forcing from an all-white western half.",spans},null,2));