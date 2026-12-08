import {checkOrder} from "./matched-forced-rectangles.mjs";
// Lower bounds from non-diameter distance graphs on the marked endpoints.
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

const low=Number(process.argv[2]),high=Number(process.argv[3]),dump=process.argv[4]==="--placements";
if(!(low>=4&&high<=18&&low<=high))throw Error("specify an interval of matching sizes between 4 and 18");
const tab=new Uint8Array(1<<22),stats=Array.from({length:26},()=>Array.from({length:26},()=>({tested:0,individual:0,capacity:0,orientation:0,witness:null})));
const dot=(a,b)=>mod(a%5*(b%5)+2*(a/5|0)*(b/5|0));
const sub=(a,b)=>pack(a%5-b%5,(a/5|0)-(b/5|0));
const sum=(a,b)=>pack(a%5+b%5,(a/5|0)+(b/5|0));
const orientations=[1,2].map(h=>V.filter(z=>dot(z,z)===h && z<sub(0,z)));
const minimum=s=>s>=25?11:s>=16?9:s===15?8:s>=13?7:s>=11?6:s>=9?5:s>=8?4:0;
const sector=Array.from({length:25},(_,a)=>orientations.map(L=>L.map(v=>{
 const data=Array.from({length:5},()=>[0,0]);
 for(const b of V)if(a!==b){const d=sub(b,a),h=dot(d,d),p=dot(d,v);
  if(p)data[h][Math.min(p,5-p)-1]|=1<<b;
 }return data;
})));
function admitLeading(T,U,Q,active,degree,directions){
 for(let f=0;f<2;f++){
  const choices=T.map((a,i)=>{
   const options=[];
   for(let vi=0;vi<3;vi++){
    const v=orientations[f][vi],sets=sector[a][f][vi];
    let mask=0,ok=true;
    for(let h=1;h<=4;h++){
     if(degree[a][h]===Q[h]&&dot(v,directions[i][h])){ok=false;break;}
     if(Q[h]>2)continue;
     const [X,Y]=sets[h],t=(X&U?1:0)|(Y&U?2:0);
     if((t&&(Q[h]===1||active[h]))||t===3){ok=false;break;}
     if(Q[h]===2)mask|=t<<(2*h);
    }
    if(ok)options.push({v,mask});
   }return {a,options};
  }).sort((a,b)=>a.options.length-b.options.length);
  if(!choices[0].options.length)continue;
  const picked=[];
  function go(i,seen){
   if(i===choices.length)return true;
   const {a,options}=choices[i];
   for(const {v,mask} of options){
    const next=seen|mask;if(next&(next>>>1)&0x154)continue;
    let ok=true;
    for(let j=0;j<i;j++){
     const d=sub(a,choices[j].a),h=dot(d,d);if(Q[h]>=4)continue;
     const p=dot(d,v),q=dot(d,picked[j]),vals=1|(1<<p)|(1<<q)|(1<<((p+q)%5));
     if(bits(vals)>Q[h]){ok=false;break;}
    }
    if(!ok)continue;picked[i]=v;if(go(i+1,next))return true;
   }return false;
  }
  if(go(0,0))return true;
 }
 return false;
}

for(let mask=3;mask<1<<25;mask+=4){
 const t=bits(mask);
 if(t<low||t>high||tab[mask>>>3]&(1<<(mask&7)))continue;
 for(const p of maps){
  const x=p[mask&31]|p[32+(mask>>>5&31)]|p[64+(mask>>>10&31)]|p[96+(mask>>>15&31)]|p[128+(mask>>>20)];
  tab[x>>>3]|=1<<(x&7);
 }
 const T=V.filter(i=>mask&(1<<i)),outside=V.filter(i=>!(mask&(1<<i)));
 const max=new Uint8Array(5),active=new Uint8Array(5),tot=new Uint8Array(5),directions=[];
 const degree=neigh.map(L=>L.map(B=>bits(B&mask)));
 for(const a of T){
  const force=[null,0,0,0,0];
  for(let h=1;h<=4;h++){
   const d=degree[a][h];max[h]=Math.max(max[h],d);active[h]+=d>0;tot[h]+=d;
   for(const b of T)if(neigh[a][h]&(1<<b))force[h]=sum(force[h],sub(b,a));
  }
  directions.push(force);
 }
 const req0=Math.max(t,max.reduce((a,b)=>a+b));
 const sums=Array.from({length:5},()=>new Uint16Array(1<<outside.length));
 const identifiers=new Int32Array(1<<outside.length);
 for(let h=1;h<=4;h++)sums[h][0]=2*tot[h];
 const orientationCache=new Map(),orderCache=new Map();
 for(let w=0;w<1<<outside.length;w++){
  const bit=w&-w,prev=w^bit;
  if(w){
   const a=outside[31-Math.clz32(bit)],others=identifiers[prev];
   identifiers[w]=others|1<<a;
   for(let h=1;h<=4;h++)sums[h][w]=sums[h][prev]+2*degree[a][h]+bits(others&neigh[a][h]);
  }
  const q=bits(w),s=t+q,n=s+t,r=stats[t][s];r.tested++;
  const required=Math.max(req0,minimum(s));
  if(n*(n-1)/2-t<required*(n+1))continue;
  let ok=true,all=0,physical=0,code=0;
  for(let h=1;h<=4;h++){
   const E=sums[h][w],Q=Math.floor(E/(n+1));
   const d=Math.max(max[h],max[h]?2:0,s>=20?(max[h]?3:2):0,E?1:0);
   if(Q<d){ok=false;break;}
   all+=Q;
   const extra=E-2*tot[h],perHue=n+1-2*active[h];
   const bound=Math.min(Q,Math.floor(extra/perHue));
   if(bound<d){physical=-100;continue;}
   physical+=bound;
   code=code*8+bound;
  }
  if(!ok||all<required)continue;
  r.individual++;
  if(physical<required)continue;
  r.capacity++;
  let oriented=orientationCache.get(code);
  if(oriented===undefined){
   const quota=[0,(code>>9)&7,(code>>6)&7,(code>>3)&7,code&7];
   const parity=T.every(a=>[1,2,3,4].filter(h=>(quota[h]&1)&&degree[a][h]===quota[h]).length<=1);
   oriented=parity && orientations.some(L=>T.every((a,i)=>L.some(v=>[1,2,3,4].every(h=>
    degree[a][h]!==quota[h]||dot(v,directions[i][h])===0))));
   orientationCache.set(code,oriented);
  }
  if(!oriented)continue;
  r.orientation++;
  const Q=[0,(code>>9)&7,(code>>6)&7,(code>>3)&7,code&7];
  if(!admitLeading(T,mask|identifiers[w],Q,active,degree,directions))continue;
  r.leading=(r.leading||0)+1;
  let order=orderCache.get(code);if(!order){order=checkOrder(mask,code);orderCache.set(code,order);}
  if(!order.witness)continue;
  r.cyclic=(r.cyclic||0)+1;if(dump)console.log("placement "+mask+" "+(mask|identifiers[w])+" "+code);
  if(!r.witness)r.witness={marked:T,single:outside.filter((_,i)=>w&(1<<i)),quota:order.quota,order:order.witness};
 }
}
const rows=[];
for(let t=low;t<=high;t++)for(let s=t;s<=25;s++)rows.push({t,s,...stats[t][s]});
console.log(JSON.stringify({matchingSizes:[low,high],rows},null,2));
