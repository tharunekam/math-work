export function encodeRules(rows) {
 const bytes=[];let parent=0,previous=0n;
 function write(n){while(n>=128n){bytes.push(Number(n&127n)|128);n>>=7n;}bytes.push(Number(n));}
 for(const [k,hex]of rows){const mask=BigInt('0x'+hex);if(k<parent||k===parent&&mask<=previous)throw Error('rules unsorted');
  write(BigInt(k-parent));write(mask-(k===parent?previous:0n));parent=k;previous=mask;}
 const alphabet='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';let text='';
 for(let j=0;j<bytes.length;j+=3){const v=(bytes[j]<<16)|((bytes[j+1]||0)<<8)|(bytes[j+2]||0);
  text+=alphabet[v>>18]+alphabet[v>>12&63]+(j+1<bytes.length?alphabet[v>>6&63]:'=')+(j+2<bytes.length?alphabet[v&63]:'=');}
 return text;
}
export function decodeRules(text){
 const code='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/',bytes=[];
 let n=0,b=0;for(const c of text){const j=code.indexOf(c);if(j<0)continue;b=(b<<6)|j;n+=6;if(n>=8){n-=8;bytes.push(b>>n&255);}}
 let i=0,parent=0,mask=0n;const rows=[];
 function read(){let x=0n,s=0n;for(;;){if(i>=bytes.length)throw Error('truncated varint');const k=bytes[i++];x|=BigInt(k&127)<<s;if(k<128)return x;s+=7n;}}
 while(i<bytes.length){const step=Number(read());parent+=step;mask=(step?0n:mask)+read();rows.push([parent,mask.toString(16)]);}
 return rows;
}