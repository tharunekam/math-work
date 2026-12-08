import {pathToFileURL} from "node:url";
function unitChart(n){
 const mod=x=>(x%5+5)%5,uid=(x,y)=>mod(x)+5*mod(y),xy=Array.from({length:25},(_,i)=>[i%5,i/5|0]);
 const nrm=(x,y)=>x*x+x*y+y*y, bank=(i,j)=>mod(nrm(xy[i][0]-xy[j][0],xy[i][1]-xy[j][1]));
 const bnk=xy.map((_,i)=>xy.map((__,j)=>bank(i,j))),trans=[];
 for(let flip=0;flip<2;flip++)for(let r=0;r<6;r++)for(const [u,v] of xy){const perm=xy.map(([x,y])=>{if(flip)[x,y]=[y,x];for(let k=0;k<r;k++)[x,y]=[-y,x+y];return uid(x+u,y+v)});trans.push(perm)}
 const perp=(a,b)=>a[0]*b[1]-a[1]*b[0],minus=(a,b)=>[a[0]-b[0],a[1]-b[1]],norm=a=>nrm(...a);const tri=[];for(let i=0;i<25;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)if(bnk[i][j]===1&&bnk[i][k]===1&&bnk[j][k]===1)tri.push([i,j,k]);
 const edge=(i,j)=>Math.min(i,j)*25+Math.max(i,j),allAdj=new Map();for(let f=0;f<tri.length;f++){const t=tri[f];for(let s=0;s<3;s++){const e=edge(t[s],t[(s+1)%3]);if(!allAdj.has(e))allAdj.set(e,[]);allAdj.get(e).push(f)}}
 const triples=tri.map(t=>t.reduce((m,i)=>m|(1<<i),0));const adjacent=tri.map((t,f)=>t.map((a,i)=>{const b=t[(i+1)%3],others=allAdj.get(edge(a,b)).filter(g=>g!==f);if(others.length!==1)throw Error('torus edge');const g=others[0];return [g,tri[g].find(c=>c!==a&&c!==b)]}));
 const visited=new Uint8Array(1<<25),full=(1<<25)-1,hist={},wit={},minimal={},models=[],records=[];
 function physical(mask){let best=0,lb=4,maxes=[0,1,1,1,1],knownHueSets=[];const seen=new Set();for(let f=0;f<tri.length;f++){if(seen.has(f)||(mask&triples[f])!==triples[f])continue;seen.add(f);const t0=tri[f],placed=new Map(t0.map((x,i)=>[x,[[0,0],[1,0],[0,1]][i]])),q=[f];for(let k=0;k<q.length;k++){const t=tri[q[k]];for(let s=0;s<3;s++){const [g,d]=adjacent[q[k]][s];if((mask&triples[g])!==triples[g])continue;const a=placed.get(t[s]),b=placed.get(t[(s+1)%3]),c=placed.get(t[(s+2)%3]),D=[a[0]+b[0]-c[0],a[1]+b[1]-c[1]];if(placed.has(d)&&placed.get(d).join()!==D.join())return {fail:'fold'};placed.set(d,D);if(!seen.has(g)){seen.add(g);q.push(g)}}}
 const vals=[new Set(),new Set(),new Set(),new Set(),new Set()];const valmap=new Map();for(const [i,A] of placed)for(const [j,B] of placed){if(j>=i)continue;const z=norm(minus(A,B)),h=bnk[i][j];if(!z||(h===1&&z!==1)||((z===1)!==(h===1)))return {fail:'unit'};if(valmap.has(z)&&valmap.get(z)!==h)return {fail:'norm'};valmap.set(z,h);vals[h].add(z)}
 for(let h=1;h<=4;h++)maxes[h]=Math.max(maxes[h],vals[h].size);
 for(const [z,h] of valmap){knownHueSets.push([z,h])}best=Math.max(best,placed.size);
 }
 // Every forced triangle here has the identical physical edge length. Its
 // reconstructed norm ratios are consequently independent of its orientation.
 const unions=Array.from({length:5},()=>new Set());for(const [z,h] of knownHueSets)unions[h].add(z);
 for(let i=1;i<5;i++)maxes[i]=Math.max(maxes[i],unions[i].size);lb=maxes.reduce((a,b)=>a+b,0);
 return {best,lb,maxes};
 }
 let reps=0,sets=0;
 function rep(m,holes){sets++;if(visited[m])return;reps++;const HO=holes;for(const perm of trans){let z=0;for(const i of HO)z|=1<<perm[i];visited[z]=1}const v=physical(full^m);const label=v.fail||('hues'+v.lb);hist[label]=(hist[label]||0)+1;if(!wit[label])wit[label]={holes:[...holes],v};if(!v.fail&&v.lb<=9){records.push({m,holes:[...holes],...v})}}
 function gen(i,rem,m,holes){if(!rem){rep(m,holes);return}for(let k=i;k<=25-rem;k++){holes.push(k);gen(k+1,rem-1,m|1<<k,holes);holes.pop()}}
 gen(0,25-n,0,[]);return {n,sets,reps,hist,wit,records};
}
export {unitChart};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const r=unitChart(20); if(r.sets!==53130||r.reps!==216||r.hist.fold!==208||r.hist.unit!==8||r.records.length!==0)throw Error('twenty-site coverage'); console.log(JSON.stringify(r,null,2));
}
