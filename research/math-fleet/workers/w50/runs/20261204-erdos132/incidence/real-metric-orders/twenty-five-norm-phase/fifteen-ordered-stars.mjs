// Enumerate rich seven-hue supports with one designated monochromatic norm.
const q=5, mod=x=>(x%5+5)%5, V=Array.from({length:25},(_,i)=>i);
const pack=(x,y)=>mod(x)+5*mod(y), sub=(a,b)=>pack(a%5-b%5,(a/5|0)-(b/5|0));
const mul=(a,b)=>pack((a%5)*(b%5)-2*(a/5|0)*(b/5|0),(a%5)*(b/5|0)+(b%5)*(a/5|0));
const cj=a=>pack(a%5,-(a/5|0)), dot=(a,b)=>mod((a%5)*(b%5)+2*(a/5|0)*(b/5|0));
const H=V.filter(i=>dot(i,i)===1), b=i=>2**i;
const orientationSets=[1,5].map(scale=>H.map(x=>mul(x,scale)).filter(x=>x<sub(0,x)));
const norms=V.map(i=>V.map(j=>dot(sub(i,j),sub(i,j))));
const adj=V.map(i=>V.reduce((a,j)=>a+(norms[i][j]===1?b(j):0),0));
const transforms=H.flatMap(h=>[V.map(x=>mul(h,x)),V.map(x=>mul(h,cj(x)))]);
const pop=v=>{v-=(v>>>1)&0x55555555;v=(v&0x33333333)+((v>>>2)&0x33333333);return ((v+(v>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};

const tableCache=new Map();
function starPatterns(r,d){
 const key=r.join('')+'/'+d;
 if(tableCache.has(key))return tableCache.get(key);
 const set=new Set(),rows=[];
 for(let m=1;m<2**r.length;m++)if(pop(m)===d)rows.push([...r.keys()].filter(i=>m&b(i)));
 for(const a of rows)for(const bb of rows)for(const cc of rows)for(const dd of rows){
  const pair=[];let good=true;
  for(let i=0;i<d;i++){
    const v0=r[a[i]],v1=r[bb[d-1-i]],v2=r[cc[d-1-i]],v3=r[dd[i]];
    if(mod(v0+v3-v1-v2)!==0){good=false;break;}
    const p=mod(v1-v0),q=mod(v2-v0);pair.push([p,Math.min(q,mod(-q))]);
  }
  if(!good)continue;
  for(const sign of [1,-1])set.add(pair.map(([p,q])=>mod(sign*p)*3+q).sort((a,b)=>a-b).join(','));
 }
 tableCache.set(key,set);return set;
}

const menus={};
for(const size of [3,4]){
 const P=Array.from({length:5**(size-1)},(_,i)=>[0,...Array.from({length:size-1},(_,j)=>Math.floor(i/5**j)%5)]);
 const viable=new Map();
 function add(key,i){viable.set(key,(viable.get(key)||0n)|(1n<<BigInt(i)));}
 P.forEach((r,i)=>{
  if(new Set(r).size<size)add('collision',i);
  for(let d=1;d<size;d++)for(const key of starPatterns(r,d))add(key,i);
 });
 menus[size]={viable,all:(1n<<BigInt(P.length))-1n};
}
const result=[];
function run(thin,t){
 const B=[0,4,4,4,4];B[thin]=3;const cap=h=>B[h]===3?2:([1,4].includes(h)?2:3);
 const stats={thin,t,supports:0,orbits:0,afterIndividual:0,partial:0,complete:0,examples:[]},seen=new Set();
 function examine(T){
  stats.supports++;let m=T.reduce((n,y)=>n|b(y),0);
  if(seen.has(m))return;stats.orbits++;
  for(const org of T)for(const g of transforms){let u=0;for(const y of T)u|=b(g[sub(y,org)]);seen.add(u);}
  const triple=T.map(x=>[1,2,3,4].map(h=>T.map((y,j)=>norms[x][y]===h?j:-1).filter(j=>j>=0)).filter(L=>L.length===3));
  const ops=T.map((x,i)=>orientationSets[0].filter(u=>triple[i].every(L=>L.some(j=>!dot(sub(x,T[j]),u)))));
  if(ops.some(x=>!x.length))return;
  stats.afterIndividual++;
  const order=T.map((x,i)=>i).sort((i,j)=>ops[i].length-ops[j].length || triple[j].length-triple[i].length);
  const D=T.map(x=>T.map(y=>sub(y,x))),A=Array(t).fill(null);
  function pick(k,allowed){
   stats.partial++;
   if(k===t){stats.complete++;if(stats.examples.length<2)stats.examples.push({T:[...T],A:[...A]});return;}
   const i=order[k];
   for(const u of ops[i]){
    A[i]=u;let ok=true;const current=allowed.slice();
    for(let n=0;n<=k && ok;n++){
     const v=order[n],by=[[],[],[],[],[]];
     for(let j=0;j<=k;j++){
      const w=order[j];if(w===v)continue;
      const h=norms[T[v]][T[w]],d=D[v][w],p=dot(d,A[v]),q=dot(d,A[w]);
      by[h].push(p*3+Math.min(q,mod(-q)));
      if(!p||!q)current[h]&=menus[B[h]].viable.get('collision');
     }
     for(let h=1;h<=4;h++)if(by[h].length){
      current[h]&=menus[B[h]].viable.get(by[h].sort((x,y)=>x-y).join(','))||0n;
      if(!current[h]){ok=false;break;}
     }
     if(ok)for(const L of triple[v]){
      if(!L.some(w=>A[w]===null||(!dot(D[v][w],A[v])&&A[v]===A[w]))){ok=false;break;}
     }
    }
    if(ok)pick(k+1,current);A[i]=null;
   }
  }
  pick(0,B.map((n,i)=>i?menus[n].all:0n));
 }
 function collect(T,start){
  if(T.length===t){examine(T);return;}
  for(let x=start;x<=25-(t-T.length);x++){
   const U=[...T,x];
   const deg=(x,h)=>U.reduce((c,y)=>c+(norms[x][y]===h),0);
   if([1,2,3,4].some(h=>deg(x,h)>cap(h)) || T.some(y=>deg(y,norms[x][y])>cap(norms[x][y])))continue;
   collect(U,x+1);
  }
 }
 collect([0],1);return stats;
}
for(const h of [1,2])for(const t of [7,8,9])result.push(run(h,t));
console.log(JSON.stringify(result,null,2));
