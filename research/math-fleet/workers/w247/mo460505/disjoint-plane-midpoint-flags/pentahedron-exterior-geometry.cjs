'use strict';
function geometryFromSupports(supportList) {
 const members=supportList.split(',').map(s=>s.split('.').map(Number)), n=45+members.length;
 const index=[0,1,2,3,4], E=[];
 for(const i of index)for(const j of index)if(i<j)E.push([i,j]);
 const disjoint=(t,u)=>!E[t].some(k=>E[u].includes(k));
 const diagonals=Array.from({length:5},()=>[]),products=new Map();let id=10;
 for(const v of index)for(let t=0;t<10;t++)for(let u=t+1;u<10;u++)if(!E[t].includes(v)&&!E[u].includes(v)&&disjoint(t,u)){
   diagonals[v].push(id);products.set(10*t+u,id++);
 }
 const orig=index.map(v=>[...E.flatMap((e,t)=>e.includes(v)?[]:[t]),...diagonals[v],...index.slice(0,4).map(()=>id++)]);
 const companions=E.map((e,t)=>{const c=E.flatMap((_,u)=>disjoint(t,u)?[u]:[]);
   return [t,...c,...c.map(u=>products.get(10*Math.min(t,u)+Math.max(t,u))),...members.flatMap((s,k)=>s.includes(t)?[45+k]:[])];});
 const planes=[...orig,...companions],lines=[],op=Array.from({length:n},()=>new Int16Array(n).fill(-1));
 function add(l){let fresh=false;for(let a=0;a<3;a++)for(let b=0;b<a;b++){
   const x=l[a],y=l[b],v=l[3-a-b];if(op[x][y]>=0&&op[x][y]!==v)throw Error('pair clash');if(op[x][y]<0)fresh=true;op[x][y]=op[y][x]=v;
 }if(fresh)lines.push(l);}
 if(planes.some(h=>h.length!==13))throw Error('plane cardinality');
 planes.forEach((H,i)=>planes.slice(0,i).forEach(J=>{const a=H.filter(x=>J.includes(x));if(a.length===3)add(a);else if(a.length!==1)throw Error('intersection');}));
 diagonals.forEach(add);
 return {n,planes,op,lines,H:companions,P:orig};
}
function allLocalOptions(z,tableFamilies,faces) {
 const permutations=a=>a.length?a.flatMap((v,i)=>permutations(a.filter((_,j)=>j!==i)).map(r=>[v,...r])):[[]];
 const tails=permutations([7,8,9,10,11,12]),n=z.n;
 const out=[];
 for(const h of faces){const H=z.H[h],basis=[...H.slice(1,4),H[0],...H.slice(4)],at=new Map(basis.map((v,i)=>[v,i]));
   const tests=z.lines.filter(l=>l.every(x=>at.has(x))).map(l=>l.map(x=>at.get(x)));
   const arr=[];
   for(const [type,T] of tableFamilies.entries())for(const A of T)for(const tail of tails){
    const im=[0,1,2,3,4,5,6,...tail],inv=new Int8Array(13);for(let i=0;i<13;i++)inv[im[i]]=i;
    if(!tests.every(([a,b,c])=>A.t[inv[a]][inv[b]]===inv[c]))continue;
    const triples=[];for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){const k=A.t[i][j];if(k>j)triples.push([basis[im[i]],basis[im[j]],basis[im[k]]]);}
    arr.push({type,triples});
   }
   out[h]=arr;
 }
 return out;
}

module.exports={geometryFromSupports,allLocalOptions};
