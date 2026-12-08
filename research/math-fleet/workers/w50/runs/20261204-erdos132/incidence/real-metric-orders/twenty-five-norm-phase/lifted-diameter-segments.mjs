import {build} from './seventeen-digit-lifts.mjs';
const points=Array.from({length:625},(_,i)=>i);
export function solveCandidates(mode,row,scale,sites,audit={}){
 const uniqueNorms=audit.uniqueNorms||[];
 const q5=x=>(x%5+5)%5, V=Array.from({length:25},(_,i)=>i);
 const sub=(a,b)=>q5(a%5-b%5)+5*q5((a/5|0)-(b/5|0));
 const mul=(a,b)=>q5((a%5)*(b%5)-2*(a/5|0)*(b/5|0))+5*q5((a%5)*(b/5|0)+(b%5)*(a/5|0));
 const dot=(a,b)=>q5((a%5)*(b%5)+2*(a/5|0)*(b/5|0)),norm=a=>dot(a,a);
 let pair=[0,1],best=0;
 for(let i=0;i<row.T.length;i++)for(let j=i+1;j<row.T.length;j++){
  const x=sub(row.T[j],row.T[i]),p=dot(x,row.A[i]),q=dot(x,row.A[j]),n=new Set([0,p,q,q5(p+q)]).size;
  if(n>best){best=n;pair=[i,j];}
 }
 const rest=row.T.map((_,i)=>i).filter(i=>!pair.includes(i)),index=[...pair,...rest];
 const diff=sub(row.T[pair[1]],row.T[pair[0]]),inv=V.find(a=>mul(a,diff)===1);
 const tr=z=>mul(sub(z,row.T[pair[0]]),inv),T=index.map(i=>tr(row.T[i])),A=index.map(i=>mul(row.A[i],inv));
 const opts=new Set(row.eligible.map(tr)),B=[0,...[1,2,3,4].map(h=>row.B[q5(h*norm(diff))])];
 const g=build(mode),size=sites-T.length,target=size-T.length;
 const mate=(p,i)=>{const u=A[i],v=q5((u%5)*scale),w=q5((u/5|0)*scale),x=p%25,y=p/25|0;
  return (x+5*v)%25+25*((y+5*w)%25);};
 const digit=p=>p%5+5*((p/25|0)%5);
 const anchors=[0,mate(0,0),1,mate(1,1)],imposed=[...new Set([g[0][1],g[mate(0,0)][1],g[0][mate(1,1)],g[mate(0,0)][mate(1,1)]])];
 if(imposed.some(x=>x%5!==1))throw Error('anchor norm');
 const opt=[[]];
 for(let h=1;h<=4;h++){const all=[];for(let m=1;m<32;m++){
  const p=[0,1,2,3,4].filter(i=>m&(1<<i)).map(i=>h+5*i);if(p.length===B[h]&&(h!==1||imposed.every(x=>p.includes(x))))all.push(p);}
  opt[h]=all;
 }
 function tri(P,x){if(!uniqueNorms.length)return false;for(let i=0;i<P.length;i++){const h=g[P[i]][x];if(!uniqueNorms.includes(h%5))continue;for(let j=0;j<i;j++)if(g[P[j]][x]===h&&g[P[i]][P[j]]===h)return true;}return false;}
 const stats={mode,T,A,B,scale,menus:0,eligible:0,branches:0,cliqueNodes:0,survive:0,sample:null};
 function extendSingles(Z,need,allow,chosen){
  const n=Z.length;if(n<need)return false;
  const bit=Z.map((_,i)=>1n<<BigInt(i)),adj=Z.map(()=>0n),index=new Map(bit.map((b,i)=>[b,i]));
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(allow[g[Z[i]][Z[j]]]){adj[i]|=bit[j];adj[j]|=bit[i];}
  function visit(mask,k){stats.cliqueNodes++;if(!k)return true;let rest=mask,color=0;const ids=[],caps=[];
   while(rest){color++;let independent=rest;while(independent){
    const b=independent&-independent,i=index.get(b);ids.push(i);caps.push(color);rest^=b;independent=(independent^b)&~adj[i];}}
   for(let j=ids.length-1;j>=0;j--){if(caps[j]<k)break;const i=ids[j];mask^=bit[i];if(tri(chosen,Z[i]))continue;chosen.push(Z[i]);if(visit(mask&adj[i],k-1))return true;chosen.pop();}return false;}
  return visit((1n<<BigInt(n))-1n,need);
 }
 for(const e of opt[1])for(const b of opt[2])for(const c of opt[3])for(const d of opt[4]){
  stats.menus++;const p=[...e,...b,...c,...d],allow=Array(25).fill(false);if(audit.valid && !audit.valid.has(p.join()))continue;for(const z of p)allow[z]=true;
  const available=points.filter(x=>!T.slice(0,2).includes(digit(x))&&anchors.every(a=>allow[g[a][x]]));
  const single=available.filter(x=>opts.has(digit(x))),set=new Set(available);
  const pairs=T.slice(2).map((t,k)=>available.filter(x=>digit(x)===t&&set.has(mate(x,k+2))).map(x=>[x,mate(x,k+2)])).sort((x,y)=>x.length-y.length);
  if(pairs.some(a=>!a.length)||new Set(single.map(digit)).size<target)continue;stats.eligible++;
  const pins=[];
  function assign(k,Z){stats.branches++;if(k===pairs.length)return extendSingles(Z,target,allow,[...anchors,...pins]);
   for(const [x,y] of pairs[k]){if(tri([...anchors,...pins],x)||tri([...anchors,...pins,x],y))continue;if(pins.some(z=>!allow[g[x][z]]||!allow[g[y][z]]))continue;
    const next=Z.filter(z=>allow[g[x][z]]&&allow[g[y][z]]);
    if(next.length<target||new Set(next.map(digit)).size<target)continue;
    pins.push(x,y);if(assign(k+1,next))return true;pins.pop();pins.pop();
   }return false;
  }
  if(assign(0,single)){stats.survive++;if(audit.onPalette)audit.onPalette(p);if(!stats.sample)stats.sample=p;}
 }
 return stats;
}
