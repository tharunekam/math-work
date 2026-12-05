function initialWords(){const W=87868,T=117324,mask=(1n<<BigInt(W))-1n;let x=1n,prev=0,cur=0;for(let t=0;t<=T+31;t++){if(t>=T){let tag=Number((x>>87866n)&3n);prev=(prev|((tag&1)<<(t-T)))>>>0;cur=(cur|(((tag>>>1)&1)<<(t-T)))>>>0;}x=((x<<2n)^((x<<1n)|x))&mask;}return {T,W,prev,cur};}
function extendBlocks(z,target){
 let {i,S,a,b,T}=z,observations=[];
 let checkpoint=i+100000000;
 while(i<target&&b!==0){
   let u=((~b)<<1)|((~b)>>>31),c=((a^b)<<1)|((a^b)>>>31);
   c^=u&((c<<1)|(c>>>31));u&=(u<<1)|(u>>>31);
   c^=u&((c<<2)|(c>>>30));u&=(u<<2)|(u>>>30);
   c^=u&((c<<4)|(c>>>28));u&=(u<<4)|(u>>>28);
   c^=u&((c<<8)|(c>>>24));u&=(u<<8)|(u>>>24);
   c^=u&((c<<16)|(c>>>16));
   if((((c>>>1)|(c<<31))^(b|c))!==(a|0))throw Error('word equation at '+i);
   let s=(S-T)&31,ones=(b>>>s)|(b<<(32-s));
   S+=32-Math.clz32(ones&(-ones));i++;
   a=b;b=c>>>0;
   if(i===checkpoint){observations.push({i,S,a,b});checkpoint+=100000000;}
 }
 let q=a>>>0;q^=q>>>16;q^=q>>>8;q^=q>>>4;q^=q>>>2;q^=q>>>1;
 return {i,S,a,b,T,stopped_zero:b===0,predecessor_parity:q&1,observations};
}
const root=initialWords(),z={i:root.W-1,S:root.T,T:root.T,a:root.prev,b:root.cur};
const firstQuarterBillion=extendBlocks(z,250000000);
const end=extendBlocks(firstQuarterBillion,1420878968);if(!end.stopped_zero||end.i!==1420878968||end.a!==799911479||end.S!==2848126829||end.predecessor_parity!==0)throw Error('first unresolved phase mismatch');
let b=0,v=0;for(let t=0;t<31;t++){b^=(end.a>>>t)&1;v|=(b<<(t+1));}v>>>=0;
if(((((v>>>1)|(v<<31))^v)>>>0)!==end.a)throw Error('even-word integration mismatch');
const branches=[v,(~v)>>>0].map(b=>({i:end.i+1,S:end.S,a:0,b,T:root.T}));
const zero=extendBlocks(branches[0],2107985254),one=extendBlocks(branches[1],2600000000);
if(zero.i!==2107985254||!zero.stopped_zero||zero.a!==1171183902||zero.predecessor_parity!==1)throw Error('odd branch mismatch');
if(one.i!==2600000000||one.stopped_zero||one.b!==1696934771)throw Error('surviving branch mismatch');
function commonSeedBit(j,choice){
 if(!Number.isSafeInteger(j)||!Number.isInteger(choice)||choice<0||choice>1)throw Error('bad position or choice');
 if(j<0||j>end.i+1)return 0;
 if(j===end.i+1)return choice;
 if(j<root.W){let x=1n,M=(1n<<BigInt(root.W))-1n;for(let t=0;t<root.T;t++)x=((x<<2n)^((x<<1n)|x))&M;return Number((x>>BigInt(j))&1n);}
 const q=extendBlocks(z,j);if(q.i!==j)throw Error('unreachable seed prefix');return q.b&1;
}
const optional=process.argv.length>2?{position:Number(process.argv[2]),seed0:commonSeedBit(Number(process.argv[2]),0),seed1:commonSeedBit(Number(process.argv[2]),1)}:null;
const result={firstZero:end,roots:branches,zero,one};if(optional)result.optional=optional;
console.log(JSON.stringify(result,null,2));
