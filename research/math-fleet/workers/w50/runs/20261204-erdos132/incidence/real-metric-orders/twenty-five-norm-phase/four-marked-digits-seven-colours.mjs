// Enumerate banks that can contain at most two hues between congruent-segment digits.
const maxSupport=4;
const V=Array.from({length:25},(_,i)=>i),mod=x=>(x%5+5)%5,pack=(x,y)=>mod(x)+5*mod(y);
const bits=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
const maps=[],neigh=V.map(()=>new Int32Array(5));
for(const a of V)for(const b of V)if(b!==a)neigh[a][mod((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2)]|=1<<b;
for(const shift of V)for(const scale of V.slice(1))for(const sign of [1,-1]){
 const p=V.map(i=>{const x=i%5,y=sign*(i/5|0),u=scale%5,v=scale/5|0;
  return 1<<pack(shift%5+x*u-2*y*v,(shift/5|0)+x*v+y*u);});
 const table=new Int32Array(5*32);
 for(let g=0;g<5;g++)for(let m=1;m<32;m++){
  const bit=m&-m;table[g*32+m]=table[g*32+(m^bit)]|p[5*g+31-Math.clz32(bit)];
 }
 maps.push(table);
}

const pop=bits,all=Array.from({length:maxSupport+1},()=>[]),seen=new Uint8Array(1<<22);
for(let mask=3;mask<1<<25;mask+=4){
 const s=pop(mask);if(s>maxSupport||seen[mask>>>3]&(1<<(mask&7)))continue;
 for(const p of maps){const x=p[mask&31]|p[32+(mask>>>5&31)]|p[64+(mask>>>10&31)]|p[96+(mask>>>15&31)]|p[128+(mask>>>20)];seen[x>>>3]|=1<<(x&7);}
 all[s].push(V.filter(z=>mask&(1<<z)));
}
const norm=(a,b)=>mod((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2),negAt=(v,w)=>pack(2*(v%5)-w%5,2*(v/5|0)-(w/5|0));

const other=Array.from({length:6},(_,i)=>i),axis=(u,v)=>{const x=mod(u%5-v%5),y=mod((u/5|0)-(v/5|0));return x?mod([0,1,3,2,4][x]*y):5;};
const qlist=[];for(let a=1;a<=4;a++)for(let b=1;b<=4;b++)for(let c=1;c<=4;c++){const d=7-a-b-c;if(d>=1&&d<=4)qlist.push([0,a,b,c,d]);}
function capacity(U,q){const dom=U.map(()=>[...other]);for(let i=0;i<U.length;i++)for(let j=0;j<i;j++){const h=norm(U[i],U[j]);if(q[h]===1)return -1;if(q[h]===2){const a=axis(U[i],U[j]);dom[i]=dom[i].filter(z=>z===a);dom[j]=dom[j].filter(z=>z===a);}}
if(dom.some(d=>!d.length))return -1;let best=-1;function assign(i,free){if(i===U.length){best=Math.max(best,free.length);return;}for(const a of dom[i])assign(i+1,free.filter(z=>q[norm(z,U[i])]!==1||axis(z,U[i])===a));}assign(0,V.filter(z=>!U.includes(z)));return best;}
const total={};const witnesses=[];for(const U of all[4]){const b=Math.max(...qlist.map(q=>capacity(U,q)));total[b]=(total[b]||0)+1;witnesses.push([U,b]);}console.log(JSON.stringify({portfolios:qlist.length,total,witnesses}));