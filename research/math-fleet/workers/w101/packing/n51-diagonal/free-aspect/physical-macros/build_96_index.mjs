// Build the sorted 96-label lookup from the existing positive catalogue and amendments.
// Three 32-bit words suffice for masks in this index; the fourth word is held at zero
// for the public searchCompatibleWords interface.
function* decodeMasks(encoded){let mask=0n,delta=0n,shift=0n;for(const c of Uint8Array.fromBase64(encoded)){
 delta|=BigInt(c&127)<<shift;if(c&128){shift+=7n;continue;}
 if(!delta)throw Error('nonpositive delta');mask+=delta;delta=shift=0n;yield mask;
}if(shift)throw Error('truncated delta');}
export function index96(oldStream,highStream,others,additions){
 const extra=[...new Set([...decodeMasks(highStream),...others.map(s=>BigInt('0x'+s)),...additions.map(s=>BigInt('0x'+s))])].sort((a,b)=>a<b?-1:a>b?1:0);
 const base=decodeMasks(oldStream),capacity=1580634+extra.length,words=Array.from({length:4},()=>new Uint32Array(capacity)),endByN=new Uint32Array(97);
 let raw=base.next(),j=0,nrows=0,n=0,prev=0n;
 while(!raw.done||j<extra.length){
 const m=raw.done?extra[j++]:j===extra.length||raw.value<extra[j]?(()=>{const q=raw.value;raw=base.next();return q;})():extra[j++];
 if(m===prev)continue;if(m<=prev||m>=(1n<<96n))throw Error('Non-increasing mask or range');prev=m;
 while(m>=(1n<<BigInt(n)))endByN[n++]=nrows;
 for(let i=0;i<3;i++)words[i][nrows]=Number(m>>BigInt(32*i)&4294967295n);nrows++;
 }
 while(n<=96)endByN[n++]=nrows;
 function value(j){return BigInt(words[0][j])|BigInt(words[1][j])<<32n|BigInt(words[2][j])<<64n;}
 function lookup(m){let lo=0,hi=nrows;const u=Number(m>>64n),v=Number(m>>32n&4294967295n),w=Number(m&4294967295n);
 while(lo<hi){const j=(lo+hi)>>>1,a=words[2][j],b=words[1][j],c=words[0][j];
 if(a<u||a===u&&(b<v||b===v&&c<w))lo=j+1;else hi=j;}return lo<nrows&&words[2][lo]===u&&words[1][lo]===v&&words[0][lo]===w?lo:undefined;}
 return {words,nrows,endByN,value,lookup};
}
