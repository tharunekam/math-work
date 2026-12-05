import {readFileSync} from 'node:fs';
const input=JSON.parse(readFileSync(new URL('./drift-six-witness.json',import.meta.url),'utf8'));
const {period:P,protectedLeft:D,width:W,horizon:H,word:w}=input;
const shift=x=>(x>>>1)|((x&1)<<(P-1));
if(w.length!==W||w.some(x=>!Number.isInteger(x)||x<0||x>=2**P))throw Error('wrong phase words');
for(let j=0;j+5<W;j++)if(shift(w[j])!==(w[j+3]^(w[j+4]|w[j+5])))throw Error('strip equation '+j);
let x=0n,y=0n;for(let i=0;i<D+W;i++){const j=i-D,bg=(j%2+2)%2;if(bg)y|=1n<<BigInt(i);if(j<0?bg:w[j]&1)x|=1n<<BigInt(i);}
if(x!==BigInt(input.seed)||y!==BigInt(input.checker))throw Error('wrong packed source');
const next=v=>(v<<2n)^((v<<1n)|v);
for(let t=0;t<=H;t++){const z=1n<<BigInt(D+5*t);if(((x^y)&((z<<1n)-1n))!==z)throw Error('wrong lowest differing bit at '+t);x=next(x);y=next(y);}
console.log(JSON.stringify({width:W,period:P,horizon:H,verifiedTimes:H+1,finalLaboratoryOffset:D+4*H}));
