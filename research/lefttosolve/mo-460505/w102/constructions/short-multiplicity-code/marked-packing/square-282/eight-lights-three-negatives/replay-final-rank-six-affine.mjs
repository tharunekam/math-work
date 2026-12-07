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
function matchAffine(row,g,limit=2000000,rootFrom=0,rootTo=1e9){
 const v=row.V,b=row.B,required=row.sat,extra=row.E,n=729,A=g.A,ray=g.ray,neg=Array.from({length:n},(_,i)=>A[i*n+i]),plus=(a,b)=>A[a*n+b];
 const pairs=[],old=Array.from({length:19},()=>new Uint8Array(19)),deny=new Uint8Array(n),mark=new Uint8Array(n);
 for(const x of v)mark[x]=deny[x]=1;
 const block=(a,c)=>{deny[ray[plus(v[a],v[c])]]=deny[ray[plus(v[a],neg[v[c]])]]=1;};
 for(const B of b)for(const a of B)for(const c of B)if(a<c){old[a][c]=old[c][a]=1;block(a,c);}
 for(let a=0;a<4;a++)for(let c=4;c<19;c++)if(!old[a][c])pairs.push([a,c]);pairs.push(...extra);for(const [a,c] of pairs)block(a,c);
 const group=pairs.map(()=>[]),options=[],pt=Array.from({length:n},()=>[]),all=Array.from({length:n},()=>[]),ord=Array.from({length:n},()=>[]),slot=Array.from({length:19},()=>Array.from({length:n},()=>[]));
 for(let k=0;k<pairs.length;k++){const [a,b]=pairs[k],U=[];for(const u of [0,v[a],neg[v[a]]])for(const w of [0,v[b],neg[v[b]]])U.push(plus(u,w));for(let x=1;x<n;x++)if(!deny[ray[x]]){const plane=U.map(t=>plus(x,t));if(plane.some(z=>!z||mark[ray[z]]))continue;for(const u of [v[a],neg[v[a]]])for(const w of [v[b],neg[v[b]]]){const y=plus(x,plus(u,w));if(y<=x||deny[ray[y]])continue;const i=options.length;options.push([k,x,y,plane]);group[k].push(i);for(const z of [x,y]){pt[z].push(i);slot[a][z].push(i);slot[b][z].push(i);}for(const z of plane){all[z].push(i);if(z!==x&&z!==y)ord[z].push(i);}}}}
 const words=(options.length+31)>>>5,mask=()=>new Uint32Array(words),set=(m,i)=>{m[i>>>5]|=1<<(i&31);},has=(m,i)=>m[i>>>5]>>>(i&31)&1,mergeList=(m,list)=>{for(const z of list)set(m,z);},banPoint=Array.from({length:n},mask);
 for(let z=1;z<n;z++){const ban=banPoint[z];mergeList(ban,all[neg[z]]);mergeList(ban,ord[z]);for(const t of v){mergeList(ban,pt[plus(z,t)]);mergeList(ban,pt[plus(z,neg[t])]);}for(const a of required)for(const h of [v[a],neg[v[a]]])for(const i of all[plus(z,h)])if(!pairs[options[i][0]].includes(a))set(ban,i);}
 const used=new Uint8Array(pairs.length),store=Array.from({length:pairs.length+1},mask),marks=[],seen=new Int32Array(n),hit=new Uint32Array(n);let nodes=0,dead=0,found=null,stopped=false;const path=[];
 function go(i,depth){if(++nodes>limit){stopped=true;return;}const [k,x,y,plane]=options[i],[a,b]=pairs[k],oldN=marks.length,bits=(1<<a)|(1<<b),hx=hit[x],hy=hit[y],ban=store[depth+1];ban.set(store[depth]);mergeList(ban,group[k]);for(const z of [x,y]){mergeList(ban,slot[a][z]);mergeList(ban,slot[b][z]);}for(const z of plane)if(z!==x&&z!==y)mergeList(ban,all[z]);
 let fail=false;for(const z of [x,y]){if(!seen[z]){if(marks.length===18){fail=true;break;}for(let j=0;j<words;j++)ban[j]|=banPoint[z][j];for(const m of marks)mergeList(ban,pt[neg[plus(z,m)]]);seen[z]=1;marks.push(z);}hit[z]|=bits;}
 used[k]=1;path.push(i);
 if(fail)dead++;else if(depth+1===pairs.length)found=path.slice();else{
 let best=1e9,sel=null;
 function consider(list){let cnt=0;for(let j=0;j<list.length;j++)if(!has(ban,list[j])&&++cnt>=best)return true;if(cnt<best){best=cnt;sel=list;}return cnt>0;}
 let alive=true;outer:for(const z of marks)for(const s of required)if(!(hit[z]>>s&1)&&!consider(slot[s][z])){alive=false;break outer;}
 if(alive)for(let c=pairs.length-1;c>=0;c--)if(!used[c]&&!consider(group[c])){alive=false;break;}
 if(!alive)dead++;else for(const t of sel){if(found||stopped)break;if(!has(ban,t))go(t,depth+1);}
 }
 path.pop();used[k]=0;while(marks.length>oldN)seen[marks.pop()]=0;hit[x]=hx;hit[y]=hy;
 }
 let chosen=0;for(let i=1;i<group.length;i++)if(group[i].length<group[chosen].length)chosen=i;const start=Math.min(rootFrom,group[chosen].length),end=Math.min(rootTo,group[chosen].length);let counted=0;for(let r=start;r<end&&!found&&!stopped;r++){go(group[chosen][r],0);counted++;}
 return {options:options.length,chosen,roots:group[chosen].length,start,end,counted,nodes,dead,found,stopped};}
import {readFileSync,writeFileSync} from "node:fs";
const [input,out]=process.argv.slice(2);if(!out)throw Error('usage: node replay-final-rank-six-affine.mjs mixed-rank-six-sections.json output.tsv');
const rows=JSON.parse(readFileSync(input,'utf8')).matching.classes,g=sixGeometry(),results=[];
for(const [id,r] of rows.entries()){const f=matchAffine(r,g);if(f.found||f.stopped||f.counted!==f.roots)throw Error('nonterminal board '+id);results.push(id+' options '+f.options+' chosen-family '+f.chosen+' oriented-roots '+f.roots+' nodes '+f.nodes+' terminals '+f.dead+' found 0');}
writeFileSync(out,results.join('\n')+'\n');
