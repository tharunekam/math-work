'use strict';
function extendFive(){
const images=new Uint8Array(16*32768);
for(let f=0;f<32768;f++)for(let x=0;x<16;x++){let y=x;for(let j=0;j<4;j++)y^=((f>>((1<<j)-1+(x%2**j)))&1)<<j;images[f*16+x]=y;}
const product=(f,g)=>{let code=0;for(let j=0;j<4;j++)for(let x=0;x<2**j;x++)code|=(images[f*16+images[g*16+x]]>>j&1)<<((1<<j)-1+x);return code;};
const permute=(vec,g)=>{let acc=0;for(let x=0;x<16;x++)acc|=((vec>>images[g*16+x])&1)<<x;return acc;};
function drive(w,x,width,needOutgoing=false){const m=2**width-1;let out=0,pow=1;for(let t=0;t<8;t++){out+=pow*Math.min(2,x>>>(width-2));pow*=3;const d=w%3;w=Math.floor(w/3);x=(x^((x<<1)|(x<<2)|(d===2?3:d)))&m;}return needOutgoing?out:x;}
let list=new Set;for(let w=0;w<3**8;w++)for(let x=0;x<16;x++)list.add(drive(w,x,4,true));
const action=(w)=>{let g=0,v=0;for(let x=0;x<16;x++){const y=drive(w,x,5);v|=((y>>4)&1)<<x;for(let j=0;j<4;j++)if(x<2**j)g|=((y>>j)&1)<<((1<<j)-1+x);}return{w,g,v};};
const lifts=[2,6,7,23].map(action),reps=new Map([[0,0]]),queue=[0];for(let i=0;i<queue.length;i++){const q=queue[i],s=reps.get(q);for(const a of lifts){const n=product(a.g,q);if(reps.has(n))continue;reps.set(n,s^permute(a.v,q));queue.push(n);}}
if(reps.size!==4096)throw Error('wrong quotient size');
const basis=new Uint32Array(16),witnesses=[];let size=0;
const add=(s,w,q)=>{for(let j=15;j>=0;j--)if(s&(1<<j)){if(basis[j])s^=basis[j];else{basis[j]=s;size++;witnesses.push([w,q,s]);return;}}};
for(let w of [...list].sort((a,b)=>a-b)){const a=action(w);for(const q of queue){const n=product(a.g,q);const k=reps.get(q)^permute(a.v,q)^reps.get(n);add(k,w,q);}}
function belongs(a){let v=a.v^reps.get(a.g);if(!reps.has(a.g))return false;for(let j=15;j>=0;j--)if(v&(1<<j))v^=basis[j];return v===0;}
const all8=Array.from({length:3**8},(_,w)=>belongs(action(w))).filter(Boolean).length;
function two(w){let g=0,v=0;for(let x=0;x<16;x++){let y=x,h=w;for(let b=0;b<2;b++){const d=h%3;h=Math.floor(h/3);y=(y^((y<<1)|(y<<2)|(d===2?3:d)))&31;}v|=((y>>>4)&1)<<x;for(let j=0;j<4;j++)if(x<2**j)g|=((y>>>j)&1)<<((1<<j)-1+x);}return{g,v};}
const acceptedTwo=Array.from({length:9},(_,w)=>belongs(two(w)));
return{arbitrary_eight_tick_words_accepted:all8,two_tick_words_accepted:acceptedTwo,input_words:list.size,quotient_order:reps.size,schreier_transitions:reps.size*list.size,independent_kernel_vectors:size,group_order:reps.size*2**size,pivot_vectors:Array.from(basis),independent_transitions:witnesses};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(extendFive(),null,2));
