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

const cap=h=>[1,4].includes(h)?2:3;
const degree=(T,x,h)=>T.filter(y=>norms[x][y]===h).length;
const tableCache=new Map();
function starPatterns(r,d){
 const key=r.join('')+'/'+d;
 if(tableCache.has(key))return tableCache.get(key);
 const set=new Set(),rows=[];
 for(let m=1;m<16;m++)if(pop(m)===d)rows.push([0,1,2,3].filter(i=>m&b(i)));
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
function paletteCheck(T,A,h,bound,hasMiddle){
 if(!bound)return true;
 const patterns=[];
 for(let x=0;x<T.length;x++){
  const near=T.map((y,j)=>[y,j]).filter(([y,j])=>norms[T[x]][y]===h);
  if(!near.length)continue;
  const proj=near.map(([y,j])=>{const v=sub(y,T[x]),p=dot(v,A[x]),q=dot(v,A[j]);return p*3+Math.min(q,mod(-q));}).sort((a,b)=>a-b).join(',');
  patterns.push([near.length,proj]);
 }
 // Translation of all four residues preserves the equations; set the first to zero.
 for(let i=0;i<5;i++)for(let j=0;j<5;j++)for(let k=0;k<5;k++){
   if(hasMiddle&&i!==j)continue;
   const r=[0,i,j,k],n=new Set(r).size;
   if(n!==bound)continue;
   if(patterns.every(([d,p])=>starPatterns(r,d).has(p)))return true;
 }
 return false;
}

const rows={afterOrdered:0,throughZero:0,orbits:0,afterIndividual:0,axisAssignments:0,compatibleMiddle:0,afterPalette:0,witnesses:[]};
const orbit=new Set();
function evaluate(T){
 rows.throughZero++;
 const mask=T.reduce((m,y)=>m|b(y),0);
 if(orbit.has(mask))return;
 rows.orbits++;
 for(const origin of T)for(const g of transforms){let m=0;for(const x of T)m|=b(g[sub(x,origin)]);orbit.add(m);}
 const triples=T.map(x=>[1,2,3,4].map(h=>T.map((y,i)=>norms[x][y]===h?i:-1).filter(i=>i>=0)).filter(L=>L.length===3));
 const O=T.map((x,i)=>orientationSets[0].filter(u=>triples[i].every(L=>L.some(j=>!dot(sub(x,T[j]),u)))));
 if(O.some(o=>!o.length))return;
 rows.afterIndividual++;const A=[];
 function solve(i){
  if(i<T.length){for(const u of O[i]){A.push(u);solve(i+1);A.pop();}return;}
  rows.axisAssignments++;
  for(let k=0;k<T.length;k++)for(const L of triples[k])if(!L.some(j=>A[k]===A[j]&&!dot(sub(T[k],T[j]),A[k])))return;
  rows.compatibleMiddle++;
  let R=0,Z=0,I=0,J=0;
  for(let x=0;x<T.length;x++)for(let y=0;y<x;y++){
    const d=sub(T[x],T[y]),h=b(dot(d,d)-1),p=dot(d,A[x]),q=dot(d,A[y]);
    if(!p||!q)Z|=h;
    else if(p!==q&&p!==mod(-q))R|=h;
    else if(p===1||p===4)I|=h;else J|=h;
  }
  if((R|(I&J))&Z)return;
  rows.afterPalette++;
  for(let h=1;h<=4;h++){
   const e=b(h-1),mid=triples.some((Ls,i)=>Ls.some(L=>norms[T[i]][T[L[0]]]===h));
   const bound=((R|(I&J))&e)?4:mid&&((I|J)&e)?3:0;
   if(!paletteCheck(T,A,h,bound,mid))return;
  }
  rows.afterOrdered++;if(rows.witnesses.length<12)rows.witnesses.push({T:[...T],A:[...A],R,Z,I,J});
 }
 solve(0);
}
function visit(T,start){
 if(T.length===9){evaluate(T);return;}
 for(let x=start;x<=25-(9-T.length);x++){
  const U=[...T,x];if([1,2,3,4].some(h=>degree(U,x,h)>cap(h)) || T.some(y=>degree(U,y,norms[x][y])>cap(norms[x][y])))continue;
  visit(U,x+1);
 }
}
visit([0],1);console.log(JSON.stringify(rows,null,2));
