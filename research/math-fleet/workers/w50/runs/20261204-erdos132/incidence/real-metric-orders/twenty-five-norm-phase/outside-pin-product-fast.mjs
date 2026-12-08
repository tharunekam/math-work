import {readFileSync} from "node:fs";
const data=new Map();
for(const line of readFileSync(process.argv[2],"utf8").split(/\r?\n/)){
 if(!line.startsWith("profile "))continue;
 const [_,t,s,raw]=line.split(" "),w=raw.split(",").map(Number);
 if(Number(s)<6||w.at(-1)<20)continue;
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
 const s=U.length,n=shape.reduce((a,b)=>a+b,0),L=n+1,m=shape.at(-1),rest=shape.filter(x=>x>1).slice(0,-1).sort((a,b)=>b-a),H=Array.from({length:s},()=>new Uint8Array(s)),deg=Array.from({length:s},()=>new Uint8Array(5)),base=new Int32Array(5);
 for(let i=0;i<s;i++)for(let j=0;j<i;j++){const h=norm(U[i],U[j]);H[i][j]=H[j][i]=h;deg[i][h]++;deg[j][h]++;base[h]++;}
 let checked=0,surviving=0,visited=0;
 function ways(large){let slots=s-1,v=1;for(let i=0;i<rest.length;){let j=i+1;while(j<rest.length&&rest[j]===rest[i])j++;const count=j-i,available=rest[i]===m?s-1-large:slots;if(available<count)return 0;let choose=1;for(let k=0;k<count;k++)choose=choose*(available-k)/(k+1);v*=choose;slots-=count;i=j;}return v;}
 for(let large=0;large<s;large++){
  const Nways=ways(large);checked+=Nways;if(!Nways)continue;
  const coeff=Array.from({length:s},()=>new Uint16Array(5)),W=Array.from(base,(v,h)=>v+(m-1)*deg[large][h]);
  for(let a=0;a<s;a++)if(a!==large)for(let h=1;h<=4;h++)coeff[a][h]=deg[a][h]+(H[a][large]===h?m-1:0);
  const test=new Int8Array(25).fill(3);
  for(let a=0;a<s;a++)if(a!==large)for(let b=0;b<a;b++)if(b!==large){const ax=U[a]%5-U[large]%5,ay=(U[a]/5|0)-(U[large]/5|0),bx=U[b]%5-U[large]%5,by=(U[b]/5|0)-(U[large]/5|0),h=H[large][a],g=H[large][b],id=5*Math.min(h,g)+Math.max(h,g);test[id]=Math.min(test[id],(ax*by-ay*bx)%5===0?2:1);}
  const cond=[];for(let z=0;z<25;z++)if(test[z]<3)cond.push([Math.floor(z/5),z%5,test[z]]);
  const impossible=q=>cond.some(([h,g,k])=>m>k*q[h]*q[g]);
  let pairBonus=0;for(let i=0;i<rest.length;i++)for(let j=0;j<i;j++)pairBonus+=(rest[i]-1)*(rest[j]-1);
  const qmax=W.map((v,h)=>{const D=U.map((_,i)=>i).filter(i=>i!==large).map(i=>coeff[i][h]).sort((a,b)=>b-a);return Math.floor((v+pairBonus+rest.reduce((a,w,i)=>a+(w-1)*D[i],0))/L);});
  if(impossible(qmax))continue;
  const selected=[],Q=new Int16Array(5),deltas=rest.map(()=>new Int16Array(5));
  function go(i,mask){
   if(i===rest.length){visited++;for(let h=1;h<=4;h++){Q[h]=Math.floor(W[h]/L);if(W[h]&&!Q[h])return;}if(impossible(Q))return;
    for(const a of selected)if(Q[H[large][a]]**2<m)return;surviving++;return;}
   const w=rest[i],z=w-1,start=i&&w===rest[i-1]?selected.at(-1)+1:w===m?large+1:0;
   for(let a=start;a<s;a++)if(!(mask>>a&1)&&qmax[H[large][a]]**2>=m){
    const D=deltas[i];for(let h=1;h<=4;h++)D[h]=z*coeff[a][h];for(let j=0;j<i;j++)D[H[a][selected[j]]]+=z*(rest[j]-1);
    for(let h=1;h<=4;h++)W[h]+=D[h];selected.push(a);go(i+1,mask|1<<a);selected.pop();for(let h=1;h<=4;h++)W[h]-=D[h];
   }
  }go(0,1<<large);
 }return [checked,surviving,visited];
}
const result=[];
for(const {t,s,w} of data.values()){
 const full=[...Array(s-w.length).fill(1),...w];let checked=0,surviving=0,visited=0;
 for(const U of all[s]){const [a,b,c]=heavyCheck(U,full);checked+=a;surviving+=b;visited+=c;}
 result.push({t,s,w,checked,surviving,visited});
}
console.log(JSON.stringify(result,null,2));
