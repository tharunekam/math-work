// Orbits of occupied residue supports whose cross-distance frequencies escape the two-color diameter bound.
const maxSupport=Number(process.argv[2]||6);
if(!Number.isInteger(maxSupport)||maxSupport<2||maxSupport>15)throw Error("choose 2 through 15");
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
function bankStructure(digits) {
 const s=digits.length,graphs=[];
 for(let h=1;h<=4;h++){
  const adj=digits.map((u,i)=>digits.flatMap((v,j)=>i!==j&&norm(u,v)===h?[j]:[]));
  const parts=new Int8Array(s).fill(-1);let edges=0,bip=true,complete=true;
  for(let root=0;root<s;root++)if(parts[root]<0){
   const queue=[root],sides=[1,0];parts[root]=0;let degree=0;
   for(let i=0;i<queue.length;i++){
    const u=queue[i];degree+=adj[u].length;
    for(const v of adj[u])if(parts[v]<0){parts[v]=1-parts[u];sides[parts[v]]++;queue.push(v);}
     else if(parts[v]===parts[u])bip=false;
   }
   edges+=degree/2;if(degree!==2*sides[0]*sides[1])complete=false;
  }
  graphs.push({edges,bip,complete:bip&&complete});
 }return graphs;
}
const result=[];
for(let s=2;s<=maxSupport;s++){
 const residual=all[s].filter(digits=>{
  const graph=bankStructure(digits);
  return !graph.some(g=>g.edges&&g.complete)&&graph.some(g=>!g.bip);
 });
 result.push({s,orbits:all[s].length,unresolved:residual.length,representatives:s<=6?residual:undefined});
}
console.log(JSON.stringify(result,null,2));
