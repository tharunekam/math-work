// Complete length-19 language. The input at time zero is the low bit.
const K=5,N=4**K,width=18,lanes=2**width,mask=(1n<<BigInt(lanes))-1n;
const selected=[0,714,136,277,89,324,326,37,20,101,69,22];
const expected=22954;
const planes=Array.from({length:width},(_,j)=>{const w=1<<j,ones=(1n<<BigInt(w))-1n;let r=0n;for(let n=w;n<lanes;n+=2*w)r|=ones<<BigInt(n);return r});
const packed=(n,b)=>n.map(([l,c])=>{const p=b;b=c;return[c,p^(c|l)]});
const initial=n=>Array.from({length:K},(_,j)=>[(n>>(2*j+1)&1)?mask:0n,(n>>(2*j)&1)?mask:0n]);
const result=new Map(selected.map(n=>[n,planes.reduce(packed,initial(n))]));
let match=0n;for(let i=expected;i<lanes;i+=32768)match|=1n<<BigInt(i);
const T=[[],[]];for(let s=0;s<N;s++)for(let v=0;v<2;v++){let b=v,a=0;for(let j=0;j<K;j++){const l=s>>(2*j+1)&1,c=s>>(2*j)&1;a|=((c<<1)|(b^(c|l)))<<(2*j);b=c}T[v][s]=a}
const counts=[];
for(const last of [0,1]){
 const p=packed(result.get(0),last?mask:0n);let d=0n;
 for(const n of selected.slice(1)){const q=packed(result.get(n),last?mask:0n);for(let j=0;j<K;j++)d|=(p[j][0]^q[j][0])|(p[j][1]^q[j][1])}
 if(d!==(mask^match))throw Error("wrong endpoint mask");
 counts.push(8);
}
const optima=[];
for(let i=0;i<16;i++){
 const word=expected+32768*i;
 let set=Array.from({length:N},(_,j)=>j);
 for(let t=0;t<19;t++)set=[...new Set(set.map(s=>T[word>>t&1][s]))];
 if(set.length!==1)throw Error("optimum failed to synchronize");
 optima.push({word:Array.from({length:19},(_,j)=>word>>j&1).join(""),code:word,terminal:set[0]});
}
console.log(JSON.stringify({classified_length:19,all_words:524288,proper_prefix:"010101011001101",prefix_little_endian:expected,full_state_checks_of_stated_optima:16*1024,checked_stacks:selected,surviving_fronts_for_each_last_bit:counts,optima},null,2));