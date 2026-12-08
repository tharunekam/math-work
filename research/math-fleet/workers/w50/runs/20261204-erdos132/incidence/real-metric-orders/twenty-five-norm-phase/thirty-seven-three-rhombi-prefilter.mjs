// Necessary weighted bounds for the four 37-extra profiles with three rhombi.
const [maxSupport,doubles,triples]=process.argv.slice(2,5).map(Number);
const extras=3*3+2*triples+doubles;
const supported=["37,17,0,14","37,18,0,14","37,19,0,14","37,18,2,13","38,18,1,14","38,19,1,14","39,19,2,14","39,18,0,15","39,19,0,15","39,20,0,15"];
if(!supported.includes([extras,maxSupport,doubles,triples].join()))throw Error("unsupported profile");
const emit=process.argv.includes("--records");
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


const N1=maxSupport-3-triples-doubles,N2=doubles,s=maxSupport,L=s+extras+1,delta=15+3*triples+doubles-L;
if(N1<0||N1+N2>2||delta<0||delta>2)throw Error("outside specialized profile");
const weights=[...Array(N2).fill(2),...Array(N1).fill(1)],w0=weights[0]||0,w1=weights[1]||0;
let checked=0,passing=0;
for(const U of all[s]){
 const H=Array.from({length:s},()=>new Uint8Array(s)),deg=Array.from({length:s},()=>new Uint8Array(5)),N=new Uint8Array(5),rdeg=Array.from({length:s},()=>new Uint8Array(5));
 for(let i=0;i<s;i++)for(let j=0;j<i;j++){const h=norm(U[i],U[j]);H[i][j]=H[j][i]=h;deg[i][h]++;deg[j][h]++;N[h]++;}
 for(let i=0;i<s;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  const R=(1<<i)|(1<<j)|(1<<k),sum=new Uint8Array(5),RR=new Uint8Array(5);RR[H[i][j]]++;RR[H[i][k]]++;RR[H[j][k]]++;
  for(let h=1;h<=4;h++)sum[h]=deg[i][h]+deg[j][h]+deg[k][h];
  for(let a=0;a<s;a++){rdeg[a].fill(0);rdeg[a][H[i][a]]++;rdeg[a][H[j][a]]++;rdeg[a][H[k][a]]++;}
  for(let a=w0?0:-1;a<(w0?s:0);a++)if(a<0||!(R>>a&1))
  for(let b=w1?(w0===w1?a+1:0):-1;b<(w1?s:0);b++)if(b<0||b!==a&&!(R>>b&1)){
   checked++;let bad=0,requires=0,impossibleCal=0,mustFive=0,ok=true;
   for(let h=1;h<=4;h++){
    const ra=a<0?0:rdeg[a][h],rb=b<0?0:rdeg[b][h],ab=b>=0&&H[a][b]===h?1:0,rr=RR[h];
    const tr=sum[h]-2*rr-ra-rb,ta=a<0?0:deg[a][h]-ra-ab,tb=b<0?0:deg[b][h]-rb-ab;
    const tt=N[h]-rr-tr-ra-rb-ab-ta-tb;
    const W=16*rr+12*tr+9*tt+4*w0*ra+4*w1*rb+3*w0*ta+3*w1*tb+w0*w1*ab;
    if(W<4*L||rr&&W<6*L){ok=false;break;}
    const mixed=tr>3*delta,markedPair=tt>6*delta,outer=W-16*rr-12*tr-9*tt+72*delta,single=W<8*L||W<10*L&&outer<3*L;
    if(mixed&&W<5*L){ok=false;break;}
    const bonus=delta===2?9:delta===1?4:ab*(w0===2&&w1===2?2:1);
    const insufficient=markedPair&&single&&W-tt-2*tr-2*rr+bonus<6*L;
    if(insufficient&&rr)bad|=1<<h;
    if((mixed||rr)&&(W<(rr?7:6)*L||insufficient))requires|=1<<h;
    if(mixed&&!rr&&(W<6*L||insufficient))mustFive|=1<<h;
    const sum2=3*tt+4*tr+w0*ta+w1*tb+(w0+1)*ra+(w1+1)*rb+w0*w1*ab
      +6*delta*(delta-1)/2+2*delta*(w0+w1);
    const max49=tt+2*tr+(delta===0?Math.min(1,w0):w0)*ta+(delta===0?Math.min(1,w1):w1)*tb+w0*ra+w1*rb+w0*w1*ab
      +6*delta+8*delta*(delta-1)/2+3*delta*(w0+w1);
    if(mixed&&(sum2<2*L||max49<L))impossibleCal|=1<<h;
   }
   if(!ok)continue;
   if(![12,18].some(mask=>{const special=requires&mask;return !(bad&mask)&&!(special&(special-1))&&!(special&impossibleCal&mustFive);}))continue;
   passing++;if(emit){const doubles=(w0===2?1<<a:0)|(w1===2?1<<b:0),singles=(w0===1?1<<a:0)|(w1===1?1<<b:0);console.log(JSON.stringify([U,R,doubles,singles]));}
  }
 }
}
console.error(JSON.stringify({s,maxSupport,doubles,triples,checked,passing}));