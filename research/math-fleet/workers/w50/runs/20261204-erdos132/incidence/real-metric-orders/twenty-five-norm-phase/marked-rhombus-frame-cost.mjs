// Enumerate banks that can contain at most two hues between congruent-segment digits.
const maxSupport=11;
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

function frameCost(U){const s=U.length,bank=new Set();for(let i=0;i<s;i++)for(let j=0;j<i;j++)bank.add(norm(U[i],U[j]));let best=40;for(let expensive=0;expensive<16;expensive++){let cost=16;for(const h of bank)cost+=expensive>>h-1&1?5:2;if(cost>=best)continue;let unseen=(1<<s)-1,ok=true;while(unseen){let comp=unseen&-unseen,old=0;while(old!==comp){old=comp;for(let i=0;i<s;i++)if(comp>>i&1)for(let j=0;j<s;j++)if(i!==j&&!(expensive>>norm(U[i],U[j])-1&1))comp|=1<<j;}if(bits(comp)>3){ok=false;break;}unseen^=comp;}if(ok)best=cost;}return best;}const allRows=[];for(let s=4;s<=maxSupport;s++){const counts={};for(const U of all[s]){const k=frameCost(U);counts[k]=(counts[k]||0)+1;}allRows.push({s,counts});}console.log(JSON.stringify(allRows));