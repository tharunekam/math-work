import {build} from "./seventeen-digit-lifts.mjs";
const digits25=Array.from({length:25},(_,i)=>i);
const lifts25=digits25.map(d=>digits25.map(u=>d%5+5*(u%5)+25*((d/5|0)+5*(u/5|0))));
const pop=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4))&0x0f0f0f0f)*0x01010101>>>24;};
function prepare(table,palette) {
 const ok=new Uint8Array(25);for(const c of palette)ok[c]=1;
 const near=lifts25.map((L,d)=>d<2?1:L.reduce((m,w,u)=>ok[table[0][w]]&&ok[table[1][w]]?m|1<<u:m,0));
 const rel=new Int32Array(25*25*25);
 for(let i=2;i<25;i++)for(let j=2;j<i;j++){
   for(let aa=near[i];aa;aa&=aa-1){const a=31-Math.clz32(aa&-aa),row=table[lifts25[i][a]];
    for(let bb=near[j];bb;bb&=bb-1){const b=31-Math.clz32(bb&-bb);if(ok[row[lifts25[j][b]]]){
     rel[(25*i+j)*25+a]|=1<<b;rel[(25*j+i)*25+b]|=1<<a;
    }}
   }
 }
 return {near,rel,ok};
}
function solveDomains(ctx,support,mode,callback) {
 const {rel,near}=ctx,D=Int32Array.from(near);let nodes=0,solutions=0;
 const S=support&~3,locations=digits25.filter(z=>S&1<<z);
 if(locations.some(v=>!D[v]))return {nodes,solutions};
 function branch(domains,queue) {
  nodes++;
  while(queue){
   const lo=queue&-queue,i=31-Math.clz32(lo);queue^=lo;
   const I=domains[i],ni=pop(I);if(ni>7)continue;
   for(const j of locations)if(j!==i){
    let mask=0;const start=(25*i+j)*25,old=domains[j];
    for(let s=I;s;s&=s-1){mask|=rel[start+31-Math.clz32(s&-s)];if((mask&old)===old)break;}
    const val=old&mask;if(!val)return;
    if(val!==old){domains[j]=val;queue|=1<<j;}
   }
  }
  let best=-1,least=26;
  for(const i of locations){const n=pop(domains[i]);if(n>1&&n<least){least=n;best=i;}}
  if(best===-1) {
   if(mode==="tangent"){
    const k=locations.find(z=>(z/5|0)!==0),y=k/5|0,u=31-Math.clz32(domains[k]);
    if(locations.every(z=>{const w=31-Math.clz32(domains[z]),v=z/5|0;return (y*(w%5)-v*(u%5))%5===0&&(y*(w/5|0)-v*(u/5|0))%5===0;}))return;
   }
   solutions++;if(callback)callback([0,1,...locations.map(i=>lifts25[i][31-Math.clz32(domains[i])])]);return;
  }
  for(let m=domains[best];m;m&=m-1){const U=Int32Array.from(domains);U[best]=m&-m;branch(U,1<<best);}
 }branch(D,S);return {nodes,solutions};
}
function palettes(B,mode) {
 const q=[1,2,3,4].map(h=>Array.from({length:31},(_,i)=>i+1).filter(m=>pop(m)===B[h]&&(h!==1||m&1)));
 const out=[];
 for(const a of q[0])for(const b of q[1])for(const c of q[2])for(const d of q[3]){
  const v=[a,b,c,d];
  const orb=new Set();for(let k=1;k<=(mode==="ring"?1:4);k++){
    const m=v.map(w=>{let z=0;for(let l=0;l<5;l++)if(w&1<<l)z|=1<<(k*l%5);return z;});
    orb.add(m.join(","));
  }
  if([...orb].sort()[0]!==v.join(","))continue;
  out.push({palette:v.flatMap((w,i)=>digits25.filter(x=>x%5===i+1&&(w&1<<(x/5|0)))),multiplicity:orb.size});
 }
 return out;
}
export function fixedDomainReplay(size,mode,rows,t){
 const threshold=size+t+1,V=Array.from({length:25},(_,i)=>i);
 const mod=x=>(x%5+5)%5, digit=z=>z%5+5*((z/25|0)%5),lane=z=>[z%25/5|0,z/125|0];
 const lifts=V.map(d=>V.map(u=>d%5+5*(u%5)+25*((d/5|0)+5*(u/5|0))));
 const table=build(mode);
 const out={size,t,mode,groups:rows.length,visits:0,deepPlacements:0,deepPossible:0,samePlacements:0,samePossible:0,possible:0,samples:[]};
 function paid(f,B){
  let total=0;for(let h=1;h<5;h++){
   let max=0;for(let c=h;c<25;c+=5){
    if(f[c]&&f[c]<threshold)return false;max+=Math.floor(f[c]/threshold);
   }
   if(max<2)return false;total+=Math.min(B[h],max);
  }return total>=9;
 }
 const cohorts=new Map();for(const row of rows){const id=row[0].join();if(!cohorts.has(id))cohorts.set(id,[]);cohorts.get(id).push(row);}
 out.domainsNodes=0;out.palettes=0;
 for(const chunk of cohorts.values()){
  const B=chunk[0][0],families=palettes(B,mode);
  const rrs=chunk.map(([_,U,raw])=>({U,raw,markSet:new Set(raw)}));
  for(const {palette,multiplicity:mult} of families){
   out.palettes++;const ctx=prepare(table,palette),ok=ctx.ok;
   const near=lifts.map(L=>L.filter(w=>ok[table[0][w]]&&ok[table[1][w]]));
   for(const {U,raw,markSet} of rrs){
    const r=solveDomains(ctx,U,mode,P=>{
out.visits+=mult;const f=new Uint16Array(25),deg=Array.from({length:size},()=>new Uint8Array(25));
    const digits=P.map(digit),index=new Uint8Array(25);for(let i=0;i<size;i++)index[digits[i]]=i;
    for(let i=0;i<size;i++)for(let j=0;j<i;j++){const c=table[P[i]][P[j]];f[c]++;deg[i][c]++;deg[j][c]++;}
    const deepCoarse=palette.every(c=>{if(!f[c]||f[c]>=threshold)return true;
     const d=deg.slice(2).map(v=>v[c]).sort((a,b)=>b-a);const sum=d.slice(0,t).reduce((a,b)=>a+b,0);return f[c]+sum+Math.min(f[c],Math.floor(sum/2),t*(t-1)/2)>=threshold;});
    let deep=false;
    if(deepCoarse)for(const mask of raw){
     out.deepPlacements+=mult;const g=Uint16Array.from(f),ix=[];
     for(let m=mask;m;m&=m-1){const i=index[31-Math.clz32(m&-m)];for(const c of palette)g[c]+=deg[i][c];for(const j of ix)g[table[P[i]][P[j]]]++;ix.push(i);}
     if(paid(g,B)){deep=true;out.deepPossible+=mult;break;}
    }
    const alternatives=[[],[],[],[],[]];
    for(let i=2;i<size;i++){const z=P[i],d=digits[i],[x,y]=lane(z),opts=[[],[],[],[],[]];
     for(const w of near[d])if(w!==z&&P.every((p,j)=>i===j||ok[table[p][w]])){
      const [u,v]=lane(w);opts[mod((u-x)**2+2*(v-y)**2)].push(w);
     }
     for(let h=1;h<5;h++)if(opts[h].length)alternatives[h].push([i,opts[h]]);
    }
    let same=false;const chosen=[];
    function choose(A,start,mask){
     if(chosen.length===t){
      if(!markSet.has(mask))return false;out.samePlacements+=mult;
      const g=Uint16Array.from(f);
      for(let a=0;a<t;a++){const [i,w]=chosen[a];for(let j=0;j<size;j++)if(j!==i)g[table[P[j]][w]]++;
       for(let k=0;k<a;k++)g[table[chosen[k][1]][w]]++;}
      return paid(g,B);
     }
     for(let k=start;k<=A.length-(t-chosen.length);k++){const [i,opts]=A[k];for(const w of opts){
      if(!chosen.every(z=>ok[table[z[1]][w]]))continue;
      chosen.push([i,w]);const yes=choose(A,k+1,mask|(1<<digits[i]));chosen.pop();if(yes)return true;
     }}return false;
    }
    for(const A of alternatives)if(A.length>=t&&choose(A,0,0)){same=true;out.samePossible+=mult;break;}
    if(same||deep){out.possible+=mult;if(out.samples.length<4)out.samples.push({P,B,U,same,deep});}
    });out.domainsNodes+=r.nodes;
   }
  }
 }return out;
}
export {palettes as correctionPalettes};
