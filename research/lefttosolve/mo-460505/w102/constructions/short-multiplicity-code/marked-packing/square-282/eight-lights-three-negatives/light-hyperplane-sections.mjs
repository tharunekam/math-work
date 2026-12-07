function sectionPairs(cls,g){const {P,M,R,orth}=g,n=729,C=cls.V.slice(0,15),w=C.map((v,i)=>i<4?4:i<12?1:2),B=cls.B,ord=new Uint8Array(n),bad=new Uint8Array(n),filled=Array.from({length:17},()=>new Uint8Array(17)),sec=(a,b)=>[P[a*n+b],M[a*n+b]],forced=[];for(const b of B)for(const i of b)for(const j of b)if(i<j){filled[i][j]=filled[j][i]=1;for(const u of sec(C[i],C[j]))ord[u]=1;}for(let h=0;h<4;h++)for(let j=h+1;j<C.length;j++)if(!filled[h][j]){forced.push([h,j]);for(const u of sec(C[h],C[j]))ord[u]=1;}bad.set(ord);for(let i=0;i<C.length;i++){bad[C[i]]=1;for(let j=0;j<i;j++)for(const u of sec(C[i],C[j]))bad[u]=1;}
 const marks=[],extra={};for(const v of R)if(!bad[v]){const rays=C.slice(0,4).flatMap(x=>sec(x,v));if(new Set(rays).size===8&&rays.every(x=>!ord[x])){marks.push(v);extra[v]=rays;}}
 const addBudget=R.map((_,q)=>3-C.slice(0,4).reduce((s,t)=>s+orth[t][q],0)),oldBudget=R.map((_,q)=>w.reduce((s,t,i)=>s+t*orth[C[i]][q],0)-3*B.filter(b=>b.every(i=>orth[C[i]][q])).length-forced.filter(([a,b])=>orth[C[a]][q]&&orth[C[b]][q]).length);
 let geometric=0,hyperplane=0,patterns=0;const sections=[];for(let i=0;i<marks.length;i++)for(let j=0;j<i;j++){const x=marks[i],y=marks[j],newO=[...extra[x],...extra[y]];if(sec(x,y).some(u=>C.includes(u))||extra[x].some((v,i)=>extra[y].some((t,j)=>v===t&&(i>>1)!==(j>>1))))continue;geometric++;const budget=oldBudget.map((a,q)=>a+addBudget[q]*(orth[x][q]+orth[y][q]));if(budget.some(s=>s<0))continue;hyperplane++;
 const vv=[...C,x,y],used=new Uint8Array(ord),pairs=[],graphs=[];for(const v of newO)used[v]=1;for(let a=12;a<17;a++)for(let b=Math.max(a+1,15);b<17;b++){const u=sec(vv[a],vv[b]);if(u.every(t=>!used[t]))pairs.push([a,b,...u]);}
 const degrees=new Uint8Array(17),edges=[];function visit(k){if(k===pairs.length){if(degrees[15]<3||degrees[16]<3)return;patterns++;for(let q=0;q<R.length;q++)if(edges.reduce((s,e)=>s+(orth[vv[e[0]]][q]&&orth[vv[e[1]]][q]),0)>budget[q])return;graphs.push(edges.map(e=>e.slice(0,2)));return;}visit(k+1);const e=pairs[k],[a,b,u,v]=e;if(degrees[a]>=(a<15?2:5)||degrees[b]>=5||used[u]||used[v])return;edges.push(e);degrees[a]++;degrees[b]++;used[u]=used[v]=1;visit(k+1);edges.pop();degrees[a]--;degrees[b]--;used[u]=used[v]=0;}visit(0);if(graphs.length)sections.push({heavy:[x,y],graphs});}
 return {geometric,hyperplane,patterns,sections,graph_count:sections.reduce((s,r)=>s+r.graphs.length,0)};}
function sixGeometry(){
 const n=729, pw=[1,3,9,27,81,243,729,2187,6561,19683],A=new Uint16Array(n*n),P=new Uint16Array(n*n),M=new Uint16Array(n*n),neg=new Uint16Array(n),ray=new Uint16Array(n);
 const V=Array.from({length:n},(_,x)=>pw.slice(0,6).map(p=>Math.floor(x/p)%3));
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)A[a*n+b]=(a%3+b%3)%3+3*A[Math.floor(a/3)*n+Math.floor(b/3)];
 for(let x=0;x<n;x++){neg[x]=A[x*n+x];ray[x]=Math.min(x,neg[x])}
 for(let a=0;a<n;a++)for(let b=0;b<n;b++){P[a*n+b]=ray[A[a*n+b]];M[a*n+b]=ray[A[a*n+neg[b]]]}
 
 const C=new Array(16);const fact=new Map(), index=(H)=>H[0]*243+H[1]*81+H[2]*27+H[3]*9+H[4]*3+H[5];
  for(let t=0;t<19683;t++){const L=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>Math.floor(t/pw[i*3+j])%3));
   const det=(L[0][0]*(L[1][1]*L[2][2]-L[1][2]*L[2][1])+L[0][1]*(L[1][2]*L[2][0]-L[1][0]*L[2][2])+L[0][2]*(L[1][0]*L[2][1]-L[1][1]*L[2][0]))%3;
   if(!det)continue;const vv=(i,j)=>L[i].reduce((a,x,k)=>a+x*L[j][k],0)%3;const k=index([vv(0,0),vv(0,1),vv(1,1),vv(0,2),vv(1,2),vv(2,2)]);if(fact.has(k))continue;
   const table=new Uint8Array(27);for(let x=0;x<27;x++){const v=V[x];let j=L.map(r=>r.reduce((a,m,k)=>a+m*v[k],0)%3);table[j[0]+3*j[1]+9*j[2]]=x;} fact.set(k,table);
  }
  function recover(){
   let G=Array.from({length:6},()=>new Uint8Array(6));for(let j=0;j<12;j++){let v=V[C[j]];for(let a=0;a<6;a++)for(let b=0;b<=a;b++)G[a][b]+=v[a]*v[b];}
   for(let a=0;a<6;a++)for(let b=0;b<=a;b++)G[a][b]=G[b][a]=G[a][b]%3;
   for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++){const tab=fact.get(index([G[i][i],G[i][j],G[j][j],G[i][k],G[j][k],G[k][k]]));if(!tab)continue;
    const out=[0,0,0];for(let a=0;a<6;a++){let v=V[tab[G[a][i]+3*G[a][j]+9*G[a][k]]];for(let b=0;b<3;b++)out[b]+=pw[a]*v[b];}
    return out.map(x=>ray[x]).sort((a,b)=>a-b);
   }throw Error('failed rank-three recovery');
  }
  
 const R=Array.from({length:n},(_,i)=>i).filter(v=>v&&ray[v]===v),orth=Array.from({length:n},(_,x)=>Uint8Array.from(R,z=>+(V[x].reduce((s,a,j)=>s+a*V[z][j],0)%3===0)));
 function material({Y,B},a){for(let i=0;i<16;i++){let v=Y[i]%n;for(let j=0;j<4;j++){const t=Math.floor(Y[i]/pw[6+j])%3;if(t)v=A[v*n+(t===1?a[j]:neg[a[j]])];}C[i]=ray[v];}const negs=recover();return {C:[...C,...negs.filter(x=>!C.includes(x))],negative:negs,B};}
 function sections({C,negative,B}){
 let w=C.map((v,i)=>i<4?4:i<12?1:negative.includes(v)?2:3),need=19-C.length,covered=Array.from({length:19},()=>new Uint8Array(19)),oub=new Uint8Array(n),pair=(x,y)=>[P[x*n+y],M[x*n+y]],single=[],bad=new Uint8Array(n),tag=new Uint8Array(n);
 for(const b of B)for(let j=0;j<4;j++)for(let i=0;i<j;i++){let u=b[j],v=b[i];covered[u][v]=covered[v][u]=1;for(let t of pair(C[u],C[v]))oub[t]=1;}
 for(let h=0;h<4;h++)for(let i=4;i<C.length;i++)if(!covered[h][i]){single.push([h,i]);for(let t of pair(C[h],C[i]))oub[t]=1;}
 bad.set(oub);for(let j=0;j<C.length;j++){bad[C[j]]=1;for(let i=0;i<j;i++)for(let t of pair(C[i],C[j]))bad[t]=1;}
 const pi=new Uint8Array(bad);for(let o of R)if(oub[o])for(let a of C)for(let t of pair(o,a))pi[t]=1;
 const inside=R.filter(v=>!pi[v]),aux=[],mt=Array(n);
 for(let x of R)if(!bad[x]){let hh=C.slice(0,4).flatMap(h=>pair(x,h));if(!hh.some(t=>oub[t])&&new Set(hh).size===8){aux.push(x);mt[x]=hh;}}
 const compat=(a,b)=>!pair(a,b).some(t=>C.includes(t))&&mt[a].every((t,i)=>mt[b].every((s,j)=>s!==t||i>>1===j>>1));
 const base=R.map((_,j)=>3-C.slice(0,4).reduce((s,t)=>s+orth[t][j],0)),left=R.map((_,j)=>w.reduce((s,v,k)=>s+v*orth[C[k]][j],0)-2-3*B.filter(b=>b.every(i=>orth[C[i]][j])).length-single.filter(([h,l])=>orth[C[h]][j]&&orth[C[l]][j]).length);
 let cap=0,kept=[];
 function add(seq,options){if(seq.length===need){cap++;for(let j=0;j<R.length;j++)if(left[j]+base[j]*seq.reduce((s,t)=>s+orth[t][j],0)<0)return;kept.push(seq);return;}
  for(let j=0;j<options.length;j++){let x=options[j];add([...seq,x],options.slice(j+1).filter(y=>compat(x,y)&&seq.every(z=>!pair(z,x).includes(y))));}}
 add([],aux);return {inside,cap,kept,weights:w,extras:aux.length};
 }
 return {material,sections,pw,P,M,A,R,ray,orth};
}
import {readFileSync,writeFileSync} from 'node:fs';const [input,out]=process.argv.slice(2);if(!out)throw Error('usage: node light-hyperplane-sections.mjs light-slice-orbits.json output.json');const g=sixGeometry(),cls=JSON.parse(readFileSync(input,'utf8')).classes;writeFileSync(out,JSON.stringify(cls.map(c=>sectionPairs(c,g)))+'\n');
