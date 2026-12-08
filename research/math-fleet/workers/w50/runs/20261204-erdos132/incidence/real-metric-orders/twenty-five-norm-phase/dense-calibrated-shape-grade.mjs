import {paysNonmedianSeven} from "./nonmedian-seven-hue-tag-cuts.mjs";
import {compatibleOrdinaryComponents} from "./ordinary-five-component-contacts.mjs";
import {compatibleCalibratedComponents} from "./calibrated-five-component-lattice.mjs";
import {paysOrdinaryFive} from "./ordinary-five-weighted-cuts.mjs";
import {paysCalibratedFive} from "./calibrated-five-weighted-cuts.mjs";
// Input: node dense-calibrated-shape-grade.mjs t support comma-separated non-singleton weights.
const [t,maxSupport]=process.argv.slice(2,4).map(Number);
const shape=process.argv[4].split(",").map(Number);
const selectedOnly=process.argv.includes("--selected");
const reportCharts=process.argv.includes("--charts");
const applyThreeRhombi=process.argv.includes("--three-rhombi");
const threeRhombiChart=applyThreeRhombi?(await import("./three-rhombi-geometry-cut.mjs")).threeRhombiChart:null;
let chartCount=0;
if(reportCharts&&!selectedOnly)throw Error("--charts requires --selected");
if(shape.some(x=>![2,3,4].includes(x))||shape.reduce((v,x)=>v+x-1,0)!==t||maxSupport<shape.length||maxSupport>25)throw Error("invalid marked profile");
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
for(let mask=3;!selectedOnly&&mask<1<<25;mask+=4){
 const s=pop(mask);if(s>maxSupport||seen[mask>>>3]&(1<<(mask&7)))continue;
 for(const p of maps){const x=p[mask&31]|p[32+(mask>>>5&31)]|p[64+(mask>>>10&31)]|p[96+(mask>>>15&31)]|p[128+(mask>>>20)];seen[x>>>3]|=1<<(x&7);}
 all[s].push(V.filter(z=>mask&(1<<z)));
}
const norm=(a,b)=>mod((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2),negAt=(v,w)=>pack(2*(v%5)-w%5,2*(v/5|0)-(w/5|0));

function winds(U,mask,h){
 const slopes=[];for(let u=1;u<25;u++)if(norm(0,u)===h){const x=u%5,y=u/5|0;
 // zeta=3+j has zeta²−zeta+1=0 in F5[j]/(j²+2).
 const f=pack(3*x-2*y,x+3*y),g=pack(f%5-x,(f/5|0)-y);
 for(const [v,a,b]of [[u,1,0],[f,0,1],[g,-1,1]]){
  slopes[v]=[a,b];slopes[pack(-v%5,-(v/5|0))]=[-a,-b];}
 break;}
 const X=Array(U.length).fill(null),Y=[];
 for(let k=0;k<U.length;k++)if((mask&1<<k)&&X[k]===null){X[k]=0;Y[k]=0;const Q=[k];for(let t=0;t<Q.length;t++){
  const i=Q[t];for(let j=0;j<U.length;j++)if(mask&1<<j){const d=pack(U[j]%5-U[i]%5,(U[j]/5|0)-(U[i]/5|0)),ab=slopes[d];if(!ab)continue;
   const x=X[i]+ab[0],y=Y[i]+ab[1];if(X[j]===null){X[j]=x;Y[j]=y;Q.push(j);}else if(X[j]!==x||Y[j]!==y)return true;
  }
 }}return false;
}
let lastSupportKey,lastGeometry;
function supportGeometry(U){
 const key=U.join(",");
 if(key===lastSupportKey)return lastGeometry;
 const s=U.length;
 const H=Array.from({length:s},()=>new Uint8Array(s)),near=Array.from({length:s},()=>new Int32Array(5)),base=new Int16Array(5),degree=Array.from({length:s},()=>new Int16Array(5));
 for(let i=0;i<s;i++)for(let j=0;j<i;j++){const h=norm(U[i],U[j]);H[i][j]=H[j][i]=h;near[i][h]|=1<<j;near[j][h]|=1<<i;base[h]+=9;degree[i][h]++;degree[j][h]++;}
 const axisIndex=(x,y)=>x===0?5:mod(y*[0,1,3,2,4][x]);
 const dir=Array.from({length:s},()=>new Int8Array(s));for(let i=0;i<s;i++)for(let j=0;j<i;j++)dir[i][j]=dir[j][i]=axisIndex(mod(U[i]%5-U[j]%5),mod((U[i]/5|0)-(U[j]/5|0)));
 const perp=Array.from({length:6},(_,i)=>i===5?0:axisIndex(mod(-2*i),1));
 const ordinaryClass=Array.from({length:6},(_,i)=>{const a=i===5?2:mod(1+2*i*i);return a===1||a===4?0:1;});
 lastSupportKey=key;
 lastGeometry={H,near,base,degree,dir,perp,ordinaryClass,windCache:new Map()};
 return lastGeometry;
}
function denseTriangles(U,shape,n,selection){
 const s=U.length,L=n+1,w4=shape.filter(x=>x===4).length,w2=shape.filter(x=>x===2).length,w1=s-shape.length+shape.filter(x=>x===1).length,w3=s-w4-w2-w1;
 const delta=5*w4+3*w3+w2-L,T=w4+Math.max(0,w3-delta);
 if(w4<=delta||T<8)throw Error("requires all four-site rhombi and eight guaranteed triangle digits");
 const minimumRhombusCost=[0,0,0,0,23,26,28,28,33,33,33,36];
 const crossPairs=n*(n-1)/2-w2-3*w3-6*w4;
 if(crossPairs<L*minimumRhombusCost[Math.min(11,w4)]){
  const choose=(n,k)=>{let a=1;for(let j=1;j<=k;j++)a=a*(n-j+1)/j;return a;};
  return [choose(s,w4)*choose(s-w4,w2)*choose(s-w4-w2,w1),0];
 }
 const {H,near,base,degree,dir,perp,ordinaryClass,windCache}=supportGeometry(U);
let count=0,remaining=0;const W=Int16Array.from(base),chosen=[],dd=[];const all=(1<<s)-1;
 function picks(count,w,start,avail,mask,next){if(count===0){next(mask,avail);return;}
  for(let candidates=(selection?selection[w]:all)&avail&~((1<<start)-1);candidates;candidates&=candidates-1){const bit=candidates&-candidates,i=31-Math.clz32(bit),v=w-3;
   for(let h=1;h<=4;h++)W[h]+=3*v*degree[i][h];
   for(let k=0;k<chosen.length;k++)W[H[chosen[k]][i]]+=v*dd[k];
   chosen.push(i);dd.push(v);picks(count-1,w,i+1,avail^bit,mask|bit,next);chosen.pop();dd.pop();
   for(let k=0;k<chosen.length;k++)W[H[chosen[k]][i]]-=v*dd[k];
   for(let h=1;h<=4;h++)W[h]-=3*v*degree[i][h];
  }
 }
 picks(w4,4,0,all,0,(R,v1)=>{
  const capRejected=()=>{const choose=(n,k)=>{let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return a;};count+=choose(s-w4,w2)*choose(s-w4-w2,w1);};
  const reach=new Int32Array(5);for(let b=R;b;b&=b-1){const i=31-Math.clz32(b&-b);for(let h=1;h<=4;h++)reach[h]|=near[i][h];}
  for(let h=1;h<5;h++)if((reach[h]&R)&&W[h]<6*L)return capRejected();
   if(w4>=4){let left=R;while(left){let current=left&-left,previous=0;while(current!==previous){previous=current;for(let b=current;b;b&=b-1){const i=31-Math.clz32(b&-b);for(let h=1;h<5;h++)if(W[h]<9*L)current|=near[i][h]&R;}}if(bits(current)>=4)return capRejected();left&=~current;}}
   picks(w2,2,0,v1,0,(T2,v2)=>picks(w1,1,0,v2,0,(T1,triples)=>{
   count++;let forced=0;for(let h=1;h<=4;h++){
    if(W[h]<4*L||(W[h]<6*L&&(reach[h]&R)))return;
    if(W[h]<5*L)forced|=reach[h]&triples;
   }if(bits(forced)>delta)return;
   function valid(marked){const mask=R|marked,exactSlack=delta===w3-bits(marked),angles=exactSlack?(triples&~marked):0;
    for(let h=1;h<=4;h++)if(W[h]<6*L&&(reach[h]&marked)&&(reach[h]&angles))return false;
    for(let i=R;i;i&=i-1){const j=31-Math.clz32(i&-i);for(let h=1;h<=4;h++)if(W[h]<6*L&&bits(near[j][h]&mask)>4)return false;}
    if(w4>=4){
      let left=mask;while(left){let current=left&-left,previous=0;
       while(current!==previous){previous=current;for(let b=current;b;b&=b-1){const i=31-Math.clz32(b&-b),isR=Boolean(R&(1<<i));
        for(let h=1;h<=4;h++){
         if(W[h]<(isR?9:6)*L)current|=near[i][h]&R;
         if(W[h]<(isR?6:5)*L)current|=near[i][h]&marked;
        }
       }}if(bits(current&R)>=4)return false;left&=~current;
      }
     }
    let obstruction=windCache.get(mask);
    if(obstruction===undefined){obstruction=[0,1,2,3,4].map(h=>h?winds(U,mask,h):false);windCache.set(mask,obstruction);}
    for(let h=1;h<=4;h++)if(W[h]<5*L){
     if(obstruction[h])return false;
     let e=0;for(let b=marked;b;b&=b-1){const i=31-Math.clz32(b&-b);e+=bits(near[i][h]&marked);}e/=2;
     if(W[h]-9*e<Math.max(0,L-3*e)+3*Math.max(0,L-2*e))return false;
    }
   let ordinaryImpossible=0;
   for(let h=1;h<=4;h++)if(W[h]<6*L&&(reach[h]&marked)){
 let cap=0,mixedPairs=0;for(let i=0;i<s;i++)for(let j=0;j<i;j++)if(H[i][j]===h){const a=1<<i,b=1<<j,wi=R&a?4:triples&a?3:T2&a?2:1,wj=R&b?4:triples&b?3:T2&b?2:1;
  if(((marked&a)&&(R&b))||((marked&b)&&(R&a)))mixedPairs++;
  if((marked&a)&&(marked&b))cap++;
  else if(marked&a)cap+=Math.min(2,wj);else if(marked&b)cap+=Math.min(2,wi);
  else if(R&a)cap+=Math.min(4,2*wj);else if(R&b)cap+=Math.min(4,2*wi);else cap+=wi*wj;
 }if(cap<L)return false;if(cap-mixedPairs<L)ordinaryImpossible|=1<<h;
}let allowed=0;
    for(let sig=0;sig<2;sig++)for(let special=0;special<=4;special++){
     const nonmedian=sig===0?12:18;if((ordinaryImpossible&~nonmedian)||(ordinaryImpossible&~(1<<special)))continue;
     let good=true;
     for(let Rleft=R;Rleft;Rleft&=Rleft-1){
      const i=31-Math.clz32(Rleft&-Rleft);let can=false;
      for(let axis=0;axis<6&&!can;axis++){
       if(ordinaryClass[axis]!==sig)continue;let ok=true;
       for(let h=1;h<=4;h++){
        const isSix=W[h]>=6*L;
        const neighbours=near[i][h]&(isSix?R:mask);if(W[h]>=7*L||!neighbours)continue;
        const specialNorm=Number(h===2||h===3)!==sig;
        if(specialNorm&&special!==h){ok=false;break;}
        const selected=specialNorm?perp[axis]:axis;let on=false,off=false;
        for(let b=neighbours;b;b&=b-1){const j=31-Math.clz32(b&-b);if(dir[i][j]===selected)on=true;else off=true;}
        if(((isSix||specialNorm)&&on)||(on&&off)){ok=false;break;}
       }if(ok)can=true;
      }if(!can){good=false;break;}
     }if(good&&special&&W[special]>=6*L&&W[special]<7*L&&(reach[special]&R)){let cap=0;for(let i=0;i<s;i++)for(let j=0;j<i;j++)if(H[i][j]===special){const wi=R>>i&1?4:triples>>i&1?3:T2>>i&1?2:1,wj=R>>j&1?4:triples>>j&1?3:T2>>j&1?2:1;cap+=(mask&(1<<i|1<<j))?1:wi*wj;}if(cap<L)good=false;}if(good&&special&&W[special]<6*L&&(reach[special]&marked)){let max49=0;for(let i=0;i<s;i++)for(let j=0;j<i;j++)if(H[i][j]===special){const wi=R>>i&1?4:triples>>i&1?3:T2>>i&1?2:1,wj=R>>j&1?4:triples>>j&1?3:T2>>j&1?2:1;if((marked>>i&1)&&(marked>>j&1))max49++;
     else if(exactSlack&&(((marked>>i&1)&&(T2>>j&1))||((marked>>j&1)&&(T2>>i&1))))max49++;else if(mask>>i&1)max49+=Math.min(2,wj);else if(mask>>j&1)max49+=Math.min(2,wi);else max49+=wi*wj;}if(max49<L)good=false;
 }if(good)allowed|=1<<(5*sig+special);
    }if(!allowed)return false;
let needSeven=0;
for(let h=1;h<=4;h++)if(reach[h]&R){
 let cap=0;for(let i=0;i<s;i++)for(let j=0;j<i;j++)if(H[i][j]===h){
  const ai=1<<i,aj=1<<j,wi=R&ai?4:triples&ai?3:T2&ai?2:1,wj=R&aj?4:triples&aj?3:T2&aj?2:1;
  if((R&ai)&&(R&aj))cap+=2;
  else if((mask&ai)&&(mask&aj))cap++;
  else if(R&ai)cap+=Math.min(2,wj);else if(R&aj)cap+=Math.min(2,wi);
  else if(marked&ai)cap+=Math.min(3,wj);else if(marked&aj)cap+=Math.min(3,wi);
  else cap+=wi*wj;
 }if(cap<L){if(W[h]<7*L)return false;needSeven|=1<<h;}
}
let impossibleNonmedian=0,needCalibrated=0;
for(let h=1;h<=4;h++){
 let thin=0,tag=0,freeEdges=0,pairedShapes=0,weighted=0,markedMass=0;const bonus=Array.from({length:s},()=>new Int16Array(6));
 for(let i=0;i<s;i++)for(let j=0;j<i;j++)if(H[i][j]===h){const ai=1<<i,aj=1<<j,wi=R&ai?4:triples&ai?3:T2&ai?2:1,wj=R&aj?4:triples&aj?3:T2&aj?2:1;
  if((marked&ai)&&(marked&aj)){thin++;tag+=3;pairedShapes++;weighted+=8;markedMass+=9;}
  else if((R&ai)&&(R&aj)){thin+=16;tag+=4;pairedShapes++;weighted+=14;markedMass+=16;bonus[i][dir[i][j]]++;bonus[j][dir[i][j]]++;}
  else if(((marked&ai)&&(R&aj))||((R&ai)&&(marked&aj))){thin+=2;tag+=3;pairedShapes++;weighted+=10;markedMass+=12;bonus[(R&ai)?i:j][dir[i][j]]++;}
  else if(marked&ai){thin+=Math.min(2,wj);tag+=wj;weighted+=(angles&aj)?8:3*wj;}else if(marked&aj){thin+=Math.min(2,wi);tag+=wi;weighted+=(angles&ai)?8:3*wi;}
  else if(R&ai){thin+=Math.min(4,2*wj);tag+=wj;weighted+=(angles&aj)?11:4*wj;bonus[i][dir[i][j]]+=wj;}
  else if(R&aj){thin+=Math.min(4,2*wi);tag+=wi;weighted+=(angles&ai)?11:4*wi;bonus[j][dir[i][j]]+=wi;}else{thin+=wi*wj;tag+=wi*wj;freeEdges+=wi*wj;if(!exactSlack)weighted+=2*wi*wj;
   else if(wi===3&&wj===3)weighted+=10;
   else if(wi===3||wj===3)weighted+=Math.min(wi,wj)===2?7:4;
   else if(wi===2&&wj===2)weighted+=6;
   else weighted+=wi+wj;}
 }
 const forceSix=Boolean(reach[h]&R)||Boolean((reach[h]&marked)&&(reach[h]&angles))||Boolean(reach[h]&marked)&&thin<L;
 if(forceSix&&W[h]<6*L)return false;
 const singleCoset=freeEdges<L&&(W[h]<8*L||W[h]<10*L&&W[h]-markedMass<3*L);
 if(pairedShapes&&singleCoset){
  for(let m=R;m;m&=m-1)tag+=Math.max(...bonus[31-Math.clz32(m&-m)]);
  if(needSeven&(1<<h)){
   const pairs={};
   for(let i=0;i<s;i++)for(let j=0;j<i;j++)if(H[i][j]===h){
    const kind=u=>R>>u&1?"R":marked>>u&1?"T":angles>>u&1?"V":exactSlack&&(T2>>u&1)?"S":"P";
    const a=kind(i),b=kind(j),wi=a==="P"?(triples>>i&1?3:T2>>i&1?2:1):1,wj=b==="P"?(triples>>j&1?3:T2>>j&1?2:1):1;
    pairs[a+b]=(pairs[a+b]||0)+wi*wj;
   }
   if(!paysNonmedianSeven(pairs,L))impossibleNonmedian|=1<<h;
  }
  if(tag<2*L||weighted<6*L){
   if(forceSix)impossibleNonmedian|=1<<h;
   else if(reach[h]&marked){
    const nonmedianBits=h===2||h===3?31:992,frameBits=(1<<h)|(1<<(h+5));
    allowed&=~(nonmedianBits&~frameBits);
    needCalibrated|=1<<h;
   }
  }
 }
}if(impossibleNonmedian&12)allowed&=~31;if(impossibleNonmedian&18)allowed&=31;if(!allowed)return false;

   
for(let h=1;h<=4;h++)if((W[h]<6*L||(needCalibrated&(1<<h)))&&(reach[h]&marked)){
 const ordinaryBits=h===2||h===3?992:31;
 const frameBits=(1<<h)|(1<<(h+5));
 const pairs={};let free=0;
 for(let i=0;i<s;i++)for(let j=0;j<i;j++)if(H[i][j]===h){
  const ti=R>>i&1?"R":marked>>i&1?"T":null,tj=R>>j&1?"R":marked>>j&1?"T":null;
  const wi=R>>i&1?4:triples>>i&1?3:T2>>i&1?2:1,wj=R>>j&1?4:triples>>j&1?3:T2>>j&1?2:1;
  if(!ti&&!tj){free+=wi*wj;continue;}
  let key;if(ti&&tj)key=ti===tj?ti+tj:"TR";
  else{const w=ti?wj:wi;key=(ti||tj)+(w===2&&exactSlack?"2s":String(w));}
  pairs[key]=(pairs[key]||0)+1;
 }
 if(W[h]<6*L&&(allowed&ordinaryBits)&&(!paysOrdinaryFive(pairs,free,L)||!compatibleOrdinaryComponents(U,h,R,marked,near)))allowed&=~ordinaryBits;
 const calibratedBits=frameBits&~ordinaryBits;
 if((allowed&calibratedBits)&&(!paysCalibratedFive(pairs,free,L)||!compatibleCalibratedComponents(U,h,R,marked,near)))allowed&=~calibratedBits;
 if(!allowed)return false;
}if(applyThreeRhombi&&allowed)allowed=threeRhombiChart(U,H,R,T2,T1,marked,angles,exactSlack,allowed,W,L);
if(reportCharts&&allowed){chartCount++;console.log(JSON.stringify({U,R,T2,T1,marked,angles,exactSlack,allowed,W:[...W]}));return false;}
return Boolean(allowed);}
    function choose(exempt,start,left){
     if(!left)return valid(triples&~exempt);
     for(let b=(triples&~exempt)&~((1<<start)-1);b;b&=b-1){const bit=b&-b;if(choose(exempt|bit,32-Math.clz32(bit),left-1))return true;}
     return false;
    }
    for(let exempt=bits(forced);exempt<=Math.min(w3,delta);exempt++){
     if(choose(forced,0,exempt-bits(forced))){remaining++;return;}
    }
  }));
 });return [count,remaining];
}
if(selectedOnly){
 const {createInterface}=await import("node:readline");
 let checked=0,surviving=0;
 for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})){
  if(!line.trim())continue;
  const [U,rhombi,doubles,singles]=JSON.parse(line),n=U.length;
  if(n!==maxSupport||new Set(U).size!==n||U.some(x=>!Number.isInteger(x)||x<0||x>=25))throw Error("invalid selected support");
  if([rhombi,doubles,singles].some(m=>!Number.isInteger(m)||m<0||m>=(1<<n))||(rhombi&doubles)||(rhombi&singles)||(doubles&singles))throw Error("invalid selected masks");
  if(bits(rhombi)!==shape.filter(w=>w===4).length||bits(doubles)!==shape.filter(w=>w===2).length||bits(singles)!==n-shape.length)throw Error("wrong selected weights");
  checked++;const prior=chartCount,result=denseTriangles(U,shape,t+n,{1:singles,2:doubles,4:rhombi});
  if(result[1]>1)throw Error("selected weight placement duplicated");
  surviving+=reportCharts?Number(chartCount>prior):result[1];
 }
 if(reportCharts)console.error(JSON.stringify({t,s:maxSupport,shape,selected:checked,surviving,chartCount}));
 else console.log(JSON.stringify({t,s:maxSupport,shape,selected:checked,surviving}));
}else{
const out=all[maxSupport].reduce(([checked,surviving],U)=>{const [a,b]=denseTriangles(U,shape,t+maxSupport);return [checked+a,surviving+b];},[0,0]);
console.log(JSON.stringify({t,s:maxSupport,shape,checked:out[0],surviving:out[1]}));
}
