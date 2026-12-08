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
const seen=new Uint8Array(1<<22),rows=Array.from({length:26},(_,t)=>({t,normalizedOrbits:0,minimumDegreeSum:25,minimizingOrbits:0,witness:null}));
for(let mask=3;mask<1<<25;mask+=4){
 if(seen[mask>>>3]&(1<<(mask&7)))continue;
 for(const p of maps){
  const x=p[mask&31]|p[32+(mask>>>5&31)]|p[64+(mask>>>10&31)]|p[96+(mask>>>15&31)]|p[128+(mask>>>20)];
  seen[x>>>3]|=1<<(x&7);
 }
 const r=rows[bits(mask)];r.normalizedOrbits++;const byBank=new Uint8Array(5);
 for(let s=mask;s;s&=s-1){const i=31-Math.clz32(s&-s);for(let h=1;h<5;h++)byBank[h]=Math.max(byBank[h],bits(mask&neigh[i][h]));}
 const sum=byBank.reduce((a,b)=>a+b,0);
 if(sum<r.minimumDegreeSum){
  r.minimumDegreeSum=sum;r.minimizingOrbits=0;r.witness={digits:V.filter(i=>mask&(1<<i)),bankMaxima:[...byBank].slice(1)};
 }
 if(sum===r.minimumDegreeSum)r.minimizingOrbits++;
}
for(const r of rows.slice(2)){
 r.crossLengthLowerBound=Math.max(r.t,r.minimumDegreeSum);r.excludedSupports=[];
 for(let s=r.t;s<=25;s++){
  const n=s+r.t;if(Math.floor((n*(n-1)/2-r.t)/(n+1))<r.crossLengthLowerBound)
   r.excludedSupports.push(s);
 }
}
console.log(JSON.stringify({scope:"Disjoint diameter matching in t distinct normalized F25 digits, with a singleton in all other occupied digits",rows:rows.slice(2)},null,2));
