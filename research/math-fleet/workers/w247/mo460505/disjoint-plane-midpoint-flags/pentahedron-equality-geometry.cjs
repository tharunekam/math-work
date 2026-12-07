'use strict';

function sixtyFive(kind) {
 const E=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)E.push([i,j]);
 const edge=(i,j)=>E.findIndex(e=>e.includes(i)&&e.includes(j));
 const disjoint=(a,b)=>!E[a].some(x=>E[b].includes(x));
 // Opposite-pair products use 15 different labels, grouped by their unique original plane.
 const D=new Map(),Di=Array.from({length:5},()=>[]);let id=10;
 for(let i=0;i<5;i++)for(let t=0;t<10;t++)for(let u=t+1;u<10;u++)if(disjoint(t,u)&&!E[t].includes(i)&&!E[u].includes(i)){
  D.set(t*10+u,id);Di[i].push(id++);
 }
 const prod=(a,b)=>D.get(10*Math.min(a,b)+Math.max(a,b));
 const P=Array.from({length:5},(_,i)=>[...E.flatMap((e,k)=>e.includes(i)?[]:[k]),...Di[i],...Array.from({length:4},()=>id++)]);
 const X=Array.from({length:10},()=>[]);
 if(kind==='star'){
  for(let i=0;i<5;i++)for(let j=0;j<5;j++)if(i!==j){const v=id++;
   for(let k=0;k<5;k++)if(k!==i&&k!==j)X[edge(i,k)].push(v);}
 }else{
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++){
    const pair=[id++,id++];for(const t of [edge(i,j),edge(i,k),edge(j,k)])X[t].push(...pair);}
 }
 const H=E.map((e,t)=>{const L=E.flatMap((_,s)=>disjoint(t,s)?[s]:[]);return [t,...L,...L.map(s=>prod(t,s)),...X[t]];});
 const planes=[...P,...H],op=Array.from({length:65},()=>new Int16Array(65).fill(-1)), lines=[];
 function triple(a,b,c){const L=[a,b,c];let add=false;for(let i=0;i<3;i++)for(let j=0;j<i;j++){
  const u=L[i],v=L[j],w=L[3-i-j];if(op[u][v]>=0&&op[u][v]!==w)throw Error('inconsistent');
  if(op[u][v]<0)add=true;op[u][v]=op[v][u]=w;}if(add)lines.push(L);}
 for(let i=0;i<15;i++)for(let j=0;j<i;j++){const c=planes[i].filter(x=>planes[j].includes(x));if(c.length!==3)throw Error('intersection');triple(...c);}
 for(const l of Di)triple(...l);
 return {E,P,H,planes,op,lines,Di,prod,disjoint};
}
function forcedHull(z, seed) {
 const {planes,op}=z;const a=[...seed],visited=new Uint8Array(65);for(const p of a)visited[p]=1;
 let host=-1;
 for(let j=0;j<a.length;j++){
   if(a.length>13)return {reason:'size',seed,hull:a};
   const v=a[j];for(let i=0;i<j;i++){const x=op[a[i]][v];if(x>=0&&!visited[x]){visited[x]=1;a.push(x);}}
   if(a.length>13)return {reason:'size',seed,hull:a};
   for(let h=0;h<15;h++){const b=planes[h].filter(x=>visited[x]);
    if(b.length<3)continue;
    if(b.length===3&&!b.some((x,i)=>b.some((y,j)=>j>i&&op[x][y]>=0&&!b.includes(op[x][y]))))continue;
    if(host>=0&&host!==h)return {reason:'two planes',seed,hull:a,host,h};
    host=h;
    if(a.some(x=>!planes[h].includes(x)))return {reason:'foreign',seed,hull:a,host};
    for(const x of planes[h])if(!visited[x]){visited[x]=1;a.push(x);}
   }
 }
 return {size:a.length};
}
function localOptions(z, tables, onlyType=0) {
  const perms=a=>a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(t=>[x,...t])):[[]];
  const allPerm=perms([7,8,9,10,11,12]),out=[];
  for(let h=0;h<10;h++){const H=z.H[h],basis=[...H.slice(1,4),H[0],...H.slice(4)],loc=new Map(basis.map((v,i)=>[v,i]));
    const tests=z.lines.filter(l=>l.every(x=>loc.has(x))).map(l=>l.map(x=>loc.get(x)));
    const options=[];
    for(const A of tables[onlyType])for(const tail of allPerm){
      const map=[0,1,2,3,4,5,6,...tail],inv=new Int8Array(13);
      for(let i=0;i<13;i++)inv[map[i]]=i;
      if(!tests.every(([x,y,w])=>A.t[inv[x]][inv[y]]===inv[w]))continue;
      const codes=[];
      for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){const k=A.t[i][j];if(k<=j)continue;
        const b=[i,j,k].map(x=>basis[map[x]]).sort((a,b)=>a-b);codes.push(b[0]*65*65+b[1]*65+b[2]);}
      options.push({mark:A.mark<0||A.mark===3?-1:basis[A.mark],type:A.type,lines:codes});
    }
    out.push(options);
  }
  return out;
}
function commonLines(options){
  if(!options.length)throw Error('no local options');const other=options.slice(1).map(o=>new Set(o.lines));
  return options[0].lines.filter(l=>other.every(s=>s.has(l)));
}
function addLines(z, codes){
 const op=z.op.map(row=>new Int16Array(row));
 for(const w of codes){const l=[Math.floor(w/4225),Math.floor(w/65)%65,w%65];
  for(let i=0;i<3;i++)for(let j=0;j<i;j++){const a=l[i],b=l[j],c=l[3-i-j];
   if(op[a][b]>=0&&op[a][b]!==c)return null;op[a][b]=op[b][a]=c;}}
 return {...z,op};
}
module.exports={sixtyFive, forcedHull, localOptions, addLines, commonLines};
