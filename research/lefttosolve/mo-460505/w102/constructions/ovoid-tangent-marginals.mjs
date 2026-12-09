function main(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const V=Array.from({length:81},(_,x)=>[Math.floor(x/27),Math.floor(x/9)%3,Math.floor(x/3)%3,x%3]);
 const enc=v=>v.reduce((a,b)=>3*a+b,0), neg=V.map(v=>enc(v.map(x=>(3-x)%3))), norm=x=>Math.min(x,neg[x]);
 const plus=V.map(v=>V.map(u=>enc(v.map((x,i)=>(x+u[i])%3)))), sub=plus.map(r=>neg.map(n=>r[n]));
 const dot=(x,y)=>V[x].reduce((a,b,i)=>a+b*V[y][i],0)%3;
 const P=V.map((_,i)=>i).filter(i=>i&&norm(i)===i), axes=[27,9,3,1];
 const O=[27,9,3,1,13,31,38,42,50,52]; // assign from physical tuples, not assumed labels
 O.splice(0,10,...[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[0,1,1,1],[1,0,1,1],[1,1,0,2],[1,1,2,0],[1,2,1,2],[1,2,2,1]].map(enc));
 const key=S=>S.map(norm).sort((a,b)=>a-b).join(","), os=new Set(O.map(norm));
 const caps=[];
 function ext(S,C){if(S.length===10){caps.push(key(S));return}for(let i=0;i<C.length;i++){if(S.length+C.length-i<10)break;let x=C[i];if(S.some((y,j)=>S.slice(0,j).some(z=>norm(plus[y][z])===x||norm(sub[y][z])===x)))continue;ext([...S,x],C.slice(i+1).filter(t=>S.every(y=>norm(plus[x][y])!==t&&norm(sub[x][y])!==t)));}}
 ext(axes,P.filter(x=>!axes.includes(x)));assert(caps.length===24,"cap census");
 const perms=(a,k)=>k===0?[[]]:a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j),k-1).map(p=>[x,...p]));
 const signs=Array.from({length:16},(_,i)=>Array.from({length:4},(_,j)=>1+((i>>j)&1)));
 const orbit=new Set();for(const p of perms([0,1,2,3],4))for(const s of signs)orbit.add(key(O.map(x=>enc(p.map((j,i)=>V[x][j]*s[i]%3)))));
 assert(orbit.size===24&&caps.every(c=>orbit.has(c)),"signed permutations");
 const nonshort=V.map((_,i)=>i).filter(x=>x&&!os.has(norm(x)));const delta=4;
 const deltaOrb=new Set();let maps=0;
 for(const B of perms(O,4))for(const s of signs){
  const f=x=>enc([0,1,2,3].map(i=>V[x].reduce((a,b,j)=>a+b*s[j]*V[B[j]][i],0)%3));
  if(!O.every(x=>os.has(norm(f(x))))||new Set(O.map(x=>norm(f(x)))).size!==10)continue;
  if(new Set(V.map((_,i)=>f(i))).size!==81)continue;
  maps++;deltaOrb.add(f(delta));
 }
 assert(maps===2880&&deltaOrb.size===60&&nonshort.every(x=>deltaOrb.has(x)),"nonshort transitivity");
 const normals=P.filter(a=>O.filter(s=>dot(a,s)===0).length===1);assert(normals.length===10,"tangents");
 const bins=normals.map(a=>V.map((_,x)=>dot(a,x))), B=normals.map(()=>[0,0,0]);
 const S=[0,delta],counts=Array(10).fill(0),hist=Array.from({length:10},()=>Array.from({length:10},()=>Array(31).fill(0)));
 function bump(x,d){for(let a=0;a<10;a++)B[a][bins[a][x]]+=d}
 function record(w){const score=B.reduce((n,b)=>n+Math.min(...b),0);hist[w][S.length][score]++}
 function dfs(C){const k=S.length;counts[k]++;record(k);if(k<=8)for(const x of S){bump(x,1);record(k+1);bump(x,-1)}if(k<=7)for(let i=0;i<k;i++){bump(S[i],1);for(let j=i;j<k;j++){bump(S[j],1);record(k+2);bump(S[j],-1)}bump(S[i],-1)}
  if(k===9)return;
  for(let i=0;i<C.length;i++){const x=C[i],next=C.slice(i+1).filter(y=>!os.has(norm(sub[x][y]))&&S.every(z=>plus[plus[x][y]][z]!==0));S.push(x);bump(x,1);dfs(next);bump(x,-1);S.pop()}
 }
 bump(0,1);bump(delta,1);dfs(nonshort.filter(x=>x!==delta&&!os.has(norm(sub[x][delta]))&&plus[x][delta]!==0));
 const expected=[0,0,0,2,4,6,9,10,12,13], ec=[1,44,690,4916,16897,27720,20384,6264];
 assert(counts.slice(2).every((v,i)=>v===ec[i]),"support census");
 const rows=[];for(let w=2;w<=9;w++){let m=0;for(let k=Math.max(2,w-2);k<=w;k++){let h=hist[w][k],max=h.reduce((a,v,i)=>v?i:a,0);m=Math.max(m,max);rows.push({w,k,max,hist:h.map((v,i)=>v?[i,v]:null).filter(Boolean)})}assert(m===expected[w],"maximum")}
 return {caps:caps.length,orbit:orbit.size,maps,deltaOrbit:deltaOrb.size,counts,rows};
}
console.log(JSON.stringify(main(), null, 2));
