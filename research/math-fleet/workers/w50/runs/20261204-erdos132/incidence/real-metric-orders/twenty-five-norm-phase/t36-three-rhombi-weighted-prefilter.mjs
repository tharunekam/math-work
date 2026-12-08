// Fast necessary screen for the t=36 family with three rhombi, thirteen triples, and one double.
// The independent complete checker is dense-calibrated-shape-grade.mjs. Optionally emit survivors as JSONL.
const maxSupport=Number(process.argv[2]);
if(![17,18].includes(maxSupport))throw Error("expected support 17 or 18");
const printRecords=process.argv.includes("--records");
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


let checked=0,passing=0;
for(const U of all[maxSupport]){
 const s=U.length,L=36+s+1,delta=s===17?1:0;
 const H=Array.from({length:s},()=>new Uint8Array(s)),deg=Array.from({length:s},()=>new Uint8Array(5)),N=new Uint8Array(5),rdeg=Array.from({length:s},()=>new Uint8Array(5));
 for(let i=0;i<s;i++)for(let j=0;j<i;j++){const h=norm(U[i],U[j]);H[i][j]=H[j][i]=h;deg[i][h]++;deg[j][h]++;N[h]++;}
 for(let i=0;i<s;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  const R=(1<<i)|(1<<j)|(1<<k),sum=new Uint8Array(5),RR=new Uint8Array(5);RR[H[i][j]]++;RR[H[i][k]]++;RR[H[j][k]]++;
  for(let h=1;h<=4;h++)sum[h]=deg[i][h]+deg[j][h]+deg[k][h];
  for(let a=0;a<s;a++){rdeg[a].fill(0);rdeg[a][H[i][a]]++;rdeg[a][H[j][a]]++;rdeg[a][H[k][a]]++;}
  for(let a=0;a<s;a++)if(!(R>>a&1))for(let b=(s===17?-1:0);b<(s===17?0:s);b++)if(b<0||b!==a&&!(R>>b&1)){
   checked++;let bad=0,requires=0,impossibleCal=0,mustFive=0,ok=true;
   for(let h=1;h<=4;h++){
    const rd=rdeg[a][h],rs=b<0?0:rdeg[b][h],ds=b>=0&&H[a][b]===h?1:0,rr=RR[h],
     tr=sum[h]-2*rr-rd-rs,td=deg[a][h]-rd-ds,ts=b<0?0:deg[b][h]-rs-ds,tt=N[h]-rr-tr-rd-rs-ds-td-ts,
     W=16*rr+12*tr+9*tt+8*rd+4*rs+6*td+3*ts+2*ds;
    if(W<4*L||(rr&&W<6*L)){ok=false;break;}
    const guaranteedTR=tr>3*delta;
    if(guaranteedTR&&W<5*L){ok=false;break;}
    const weighted=W-tt-2*tr-2*rr+(delta?4:ds);
    const outer=W-16*rr-12*tr-9*tt+72*delta;
    const oneCoset=W<8*L||W<10*L&&outer<3*L;
    if(oneCoset&&weighted<6*L&&tt>6*delta&&rr)bad|=1<<h;
    if((guaranteedTR||rr)&&((W<(rr?7:6)*L)||(tt>6*delta&&oneCoset&&weighted<6*L)))requires|=1<<h;
    if(guaranteedTR&&!rr&&(W<6*L||tt>6*delta&&oneCoset&&weighted<6*L))mustFive|=1<<h;
    if(guaranteedTR){
     const sum2=3*tt+4*tr+2*td+ts+3*rd+2*rs+2*ds+(delta?4:0);
     const max49=tt+2*tr+(delta?2:1)*td+ts+2*rd+rs+2*ds+(delta?10:0);
     if(sum2<2*L||max49<L)impossibleCal|=1<<h;
    }
   }
   if(!ok)continue;
   let signs=0;
   for(const mask of [12,18]){
    if(bad&mask)continue;const special=requires&mask;
    if(special&(special-1))continue;
    if(special&impossibleCal&mustFive)continue;
    signs++;
   }
   if(signs){passing++;if(printRecords)console.log(JSON.stringify([U,R,1<<a,b<0?0:1<<b]));}
  }
 }
}
console.error(JSON.stringify({support:maxSupport,checked,passing}));
