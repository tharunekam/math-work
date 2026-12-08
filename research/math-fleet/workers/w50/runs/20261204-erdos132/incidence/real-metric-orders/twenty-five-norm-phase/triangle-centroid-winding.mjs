// Exhaustive orbit census for winding obstructions for a four-hue bank on congruent short triangles.
const maxSupport=18;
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
for(let s=10;s<=maxSupport;s++){let surviving=0;
 for(const U of all[s]){const mask=(1<<s)-1;
 if([1,2,3,4].some(h=>!winds(U,mask,h)))surviving++;}
 console.log(s,all[s].length,surviving);
}
export {winds};
