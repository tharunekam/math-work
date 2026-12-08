import {readFileSync} from "node:fs";
const data=new Map();
for(const line of readFileSync(process.argv[2],"utf8").split(/\r?\n/)){
 if(!line.startsWith("profile "))continue;
 const [_,t,s,raw]=line.split(" "),w=raw.split(",").map(Number);
 if(Number(s)<6||w.at(-1)<20)continue;
 if(w.filter(m=>m===w.at(-1)).length!==1)throw Error("expected a unique heavy digit");
 data.set([t,s,raw].join(" "),{t:Number(t),s:Number(s),w});
}
const maxSupport=Math.max(2,...[...data.values()].map(v=>v.s));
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

const pop=bits,all=Array.from({length:maxSupport+1},()=>[]),seen=new Uint8Array(1<<22);
for(let mask=3;mask<1<<25;mask+=4){
 const s=pop(mask);if(s>maxSupport||seen[mask>>>3]&(1<<(mask&7)))continue;
 for(const p of maps){const x=p[mask&31]|p[32+(mask>>>5&31)]|p[64+(mask>>>10&31)]|p[96+(mask>>>15&31)]|p[128+(mask>>>20)];seen[x>>>3]|=1<<(x&7);}
 all[s].push(V.filter(z=>mask&(1<<z)));
}
const norm=(a,b)=>mod((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2),negAt=(v,w)=>pack(2*(v%5)-w%5,2*(v/5|0)-(w/5|0));
function heavyCheck(U,shape){
 const s=U.length,n=shape.reduce((a,b)=>a+b,0),mod=x=>(x%5+5)%5;
 const m=shape.at(-1),H=Array.from({length:s},()=>new Uint8Array(s)),degree=Array.from({length:s},()=>new Uint8Array(5)),base=new Uint8Array(5);
 for(let i=0;i<s;i++)for(let j=0;j<i;j++){
  const h=norm(U[i],U[j]);H[i][j]=H[j][i]=h;base[h]++;degree[i][h]++;degree[j][h]++;
 }
 let checked=0,survive=0;
 for(let large=0;large<s;large++){
  const tests=new Map();
  for(let a=0;a<s;a++)if(a!==large)for(let b=0;b<a;b++)if(b!==large){
   const ax=U[a]%5-U[large]%5,ay=(U[a]/5|0)-(U[large]/5|0);
   const bx=U[b]%5-U[large]%5,by=(U[b]/5|0)-(U[large]/5|0);
   const mult=mod(ax*by-ay*bx)===0?2:1,h=H[large][a],g=H[large][b];
   const id=5*Math.min(h,g)+Math.max(h,g);
   tests.set(id,Math.min(mult,tests.get(id)||2));
  }
  const conditions=[...tests].map(([i,k])=>[i/5|0,i%5,k]);
  const W=Array.from(base,(x,h)=>x+(m-1)*degree[large][h]),occupied=[large],weights=[m];
  const rest=shape.filter(x=>x>1).slice(0,-1).sort((a,b)=>b-a),used=1<<large;
  function visit(i,current){
   if(i===rest.length){checked++;const Q=W.map(e=>Math.floor(e/(n+1)));
    if(W.some((e,h)=>e>0&&!Q[h]))return;
    if(conditions.some(([h,g,k])=>m>k*Q[h]*Q[g]))return;
    for(let j=1;j<occupied.length;j++)if(m>Q[H[large][occupied[j]]]**2)return;
    survive++;return;
   }
   const w=rest[i],start=i&&w===rest[i-1]?occupied.at(-1)+1:0;
   for(let a=start;a<s;a++)if(!(current&1<<a)){
    const d=Array.from(degree[a],x=>(w-1)*x);for(let j=0;j<occupied.length;j++)d[H[a][occupied[j]]]+=(w-1)*(weights[j]-1);
    for(let h=1;h<=4;h++)W[h]+=d[h];occupied.push(a);weights.push(w);
    visit(i+1,current|(1<<a));occupied.pop();weights.pop();for(let h=1;h<=4;h++)W[h]-=d[h];
   }
  }visit(0,used);
 }return [checked,survive];
}
const result=[];
for(const {t,s,w} of data.values()){
 const full=[...Array(s-w.length).fill(1),...w];let checked=0,surviving=0;
 for(const U of all[s]){const [a,b]=heavyCheck(U,full);checked+=a;surviving+=b;}
 result.push({t,s,w,checked,surviving});
}
console.log(JSON.stringify(result,null,2));
