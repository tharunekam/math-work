import {readFileSync} from "node:fs";
const cases=[];
for(const line of readFileSync(process.argv[2],"utf8").split(/\r?\n/)){
 if(!line.startsWith("profile "))continue;
 const [_,t,s,list]=line.split(" "),w=list.split(",").map(Number);
 if(w.at(-1)!==4||Number(s)<6)continue;
 cases.push({t:+t,s:+s,w});
}
const maxSupport=Math.max(2,...cases.map(q=>q.s));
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
function denseTriangles(U,shape,n){
 const s=U.length,L=n+1,w4=shape.filter(x=>x===4).length,w2=shape.filter(x=>x===2).length,w1=s-shape.length+shape.filter(x=>x===1).length,w3=s-w4-w2-w1;
 const delta=5*w4+3*w3+w2-L,T=w4+Math.max(0,w3-delta);
 if(w4<=delta||T<8)throw Error("requires all four-site rhombi and eight guaranteed triangle digits");
 const H=Array.from({length:s},()=>new Uint8Array(s)),near=Array.from({length:s},()=>new Int32Array(5)),base=new Int16Array(5),degree=Array.from({length:s},()=>new Int16Array(5));
 for(let i=0;i<s;i++)for(let j=0;j<i;j++){const h=norm(U[i],U[j]);H[i][j]=H[j][i]=h;near[i][h]|=1<<j;near[j][h]|=1<<i;base[h]+=9;degree[i][h]++;degree[j][h]++;}
 let count=0,remaining=0;const W=Int16Array.from(base),chosen=[],dd=[];const all=(1<<s)-1;
 function picks(count,w,start,avail,mask,next){if(count===0){next(mask,avail);return;}
  for(let candidates=avail&~((1<<start)-1);candidates;candidates&=candidates-1){const bit=candidates&-candidates,i=31-Math.clz32(bit),v=w-3;
   for(let h=1;h<=4;h++)W[h]+=3*v*degree[i][h];
   for(let k=0;k<chosen.length;k++)W[H[chosen[k]][i]]+=v*dd[k];
   chosen.push(i);dd.push(v);picks(count-1,w,i+1,avail^bit,mask|bit,next);chosen.pop();dd.pop();
   for(let k=0;k<chosen.length;k++)W[H[chosen[k]][i]]-=v*dd[k];
   for(let h=1;h<=4;h++)W[h]-=3*v*degree[i][h];
  }
 }
 picks(w4,4,0,all,0,(R,v1)=>{
  const reach=new Int32Array(5);for(let b=R;b;b&=b-1){const i=31-Math.clz32(b&-b);for(let h=1;h<=4;h++)reach[h]|=near[i][h];}
  picks(w2,2,0,v1,0,(T2,v2)=>picks(w1,1,0,v2,0,(T1,triples)=>{
   count++;let forced=0;for(let h=1;h<=4;h++){
    if(W[h]<4*L||(W[h]<6*L&&(reach[h]&R)))return;
    if(W[h]<5*L)forced|=reach[h]&triples;
   }if(bits(forced)<=delta)remaining++;
  }));
 });return [count,remaining];
}
const output=[];
for(const {t,s,w} of cases){let checked=0,surviving=0;
 for(const U of all[s]){const [a,b]=denseTriangles(U,w,s+t);checked+=a;surviving+=b;}
 output.push({t,s,w,checked,surviving});
}
console.log(JSON.stringify(output,null,2));
