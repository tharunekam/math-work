import fs from "node:fs";
import assert from "node:assert/strict";

function cylinderWalk(n){
 const mod=x=>(x%n+n)%n;
 function eg(a,b){if(!b)return[a,1,0];const [g,x,y]=eg(b,a%b);return [g,y,x-Math.floor(a/b)*y]}
 const ranks=new Int32Array(n*n).fill(-1), cols=[];
 for(let a=0;a<n;a++)for(let c=0;c<n;c++){const[g,x,y]=eg(a,c),[d,s]=eg(g,n);if(d!==1)continue;ranks[a*n+c]=cols.length;cols.push([a,c,mod(x*s),mod(y*s)])}
 const size=cols.length*n, rot=new Uint32Array(size), ir=new Uint32Array(size),J=new Int32Array(cols.length);
 for(let i=0;i<cols.length;i++){const[a,c,u,v]=cols[i];J[i]=ranks[mod(-c)*n+a];for(let k=0;k<n;k++){const b=mod(k*a-v),d=mod(k*c+u),j=ranks[b*n+d],[,,w,z]=cols[j],t=j*n+mod(-w*a-z*c);rot[i*n+k]=t;ir[t]=i*n+k}}
 const d=new Uint8Array(size),Q=new Uint32Array(size),id=ranks[n]*n;Q[0]=id;d[id]=1;let len=1,D=0;for(let i=0;i<len;i++){const g=Q[i],k=g%n,h=d[g]+1;for(const z of [k===0?g+n-1:g-1,k===n-1?g-n+1:g+1,rot[g],ir[g]])if(!d[z]){d[z]=h;Q[len++]=z;D=Math.max(D,h-1)}}if(len!==size)throw Error("reach "+n);
 const hist=new Uint32Array(D+1),grid=new Uint32Array((D+1)*cols.length),second=new Uint32Array((D+1)*cols.length);for(let i=0;i<size;i++){const h=d[i]-1;hist[h]++;grid[h*cols.length+Math.floor(i/n)]++;second[h*cols.length+Math.floor(rot[i]/n)]++}
 function makePlan(n,columns,parity,kind='c'){
 function gcd(a,b){return b?gcd(b,a%b):a}
 const lower=Array.from({length:n},()=>[]),upper=Array.from({length:n},()=>[]);
 columns.forEach(([u,v],i)=>{lower[v].push([u,i]);upper[u].push([v,i])});
 const output=[];
 for(let fixed=0;fixed<n;fixed++){
  const g=gcd(fixed,n),even=(n/g)%2===0,split=parity>=0&&even,m=split?2*g:g,cap=parity>=0&&!even?g/2:g;
  const collect=xs=>{const q=new Map;for(const[t,i]of xs){if(!q.has(t%m))q.set(t%m,[]);q.get(t%m).push(i)}return q};
  const L=collect((kind==='c'?lower:upper)[fixed]),R=kind!=='a'?L:collect(lower[fixed]);
  for(const [t,rows]of L){const eligible=[...R.keys()].filter(u=>{
    if((t*u+(kind==='a'?1:-1))%g!==0)return false;
    if(!split)return true;
    if(fixed%2===1)return ((kind==='a'?0:1)+t+u)%2===parity;
    if(kind==='a')return (t*u+1-((parity+1)%2)*g)%m===0;
    return (t*u-1-parity*g)%m===0;
  });if(eligible.length!==1)throw Error("fiber");output.push([rows,R.get(eligible[0]),cap])}
 }
 return output;
}
function boxBound(left,right,capacity){
 const a=left.slice().sort((u,v)=>v-u),b=right.slice().sort((u,v)=>v-u);let j=b.length,lsum=0,rsum=b.reduce((t,x)=>t+x,0),best=rsum;
 for(let i=1;i<=a.length;i++){lsum+=a[i-1];const t=capacity*i;while(j&&b[j-1]<=t){rsum-=b[--j]}best=Math.max(best,lsum+rsum-j*t)}
 return best
}
function capacityCut(used,ext,used2,ext2,blocks){let total=0;for(const [rows,cols,cap]of blocks){const a=rows.map(i=>ext[i]),b=cols.map(i=>ext2[i]),A=rows.map(i=>ext[i]+used[i]),B=cols.map(i=>ext2[i]+used2[i]);const h=rows.reduce((t,i)=>t+used[i],0),j=cols.reduce((t,i)=>t+used2[i],0);if(h!==j)throw Error("total "+[h,j]);total+=Math.max(boxBound(a,b,cap),boxBound(A,B,cap)-h)}return total}
 function buildForced(n,cols,rot,invrot,distance,ranks){
 const m=cols.length,N=m*n,layers=n%2===0?2:1,offset=m*layers,vertices=2*offset;
 const neg=new Int32Array(N),inverse=new Int32Array(N),reflect=new Int32Array(N),level=new Uint8Array(N);
 const mod=x=>(x%n+n)%n;
 function id(a,b,c,d){a=mod(a);b=mod(b);c=mod(c);d=mod(d);const j=ranks[a*n+c],[,,u,v]=cols[j];return j*n+mod(b*u+d*v)}
 for(let z=0;z<N;z++){const[a,c]=cols[Math.floor(z/n)],[b,d]=cols[Math.floor(rot[z]/n)];inverse[z]=id(d,-b,-c,a);reflect[z]=id(a,-b,-c,d);neg[z]=c!==0||(a!==1&&a!==n-1)?id(-a,-b,-c,-d):z;level[z]=layers===2?(c%2?(1+a+d)%2:b%2):0;}
 function right(z){const k=z%n;return [k?z-1:z+n-1,k+1===n?z-n+1:z+1,rot[z],invrot[z]]}
 let cached=null;
 return function forced(r,lower,iterate=true){
  const inside=Uint8Array.from(distance,d=>lower?d-1<=r:d-1>=r),fixed=new Uint8Array(N),visited=new Uint8Array(vertices),order=new Int32Array(vertices),part=new Int32Array(vertices),stack=new Int32Array(vertices),cursor=new Uint32Array(vertices);
  const cutIndex=lower?r:r-1;let rounds=0,count=0,changes=0;
  if(cached&&cached.index===cutIndex){fixed.set(cached.fixed);rounds=cached.rounds;count=cached.count;}else {do{
   changes=0;rounds++;visited.fill(0);let topOrder=0;
   function walk(start,rev,label){
    let top=0;stack[0]=start;cursor[0]=0;visited[start]=1;if(rev)part[start]=label;
    while(top>=0){const q=stack[top],isRight=q>=offset,base=isRight?q-offset:q,par=Math.floor(base/m),i=base%m;
     if(cursor[top]===n){if(!rev)order[topOrder++]=q;top--;continue}
     const t=i*n+cursor[top]++,z=isRight?invrot[t]:t;
     if(fixed[z]||level[z]!==par||inside[z]!==Number(isRight!==rev))continue;
     const v=isRight?par*m+Math.floor(z/n):offset+par*m+Math.floor(rot[z]/n);
     if(!visited[v]){visited[v]=1;if(rev)part[v]=label;stack[++top]=v;cursor[top]=0}
    }
   }
   for(let q=0;q<vertices;q++)if(!visited[q])walk(q,false,0);
   visited.fill(0);let j=0;for(let i=topOrder-1;i>=0;i--)if(!visited[order[i]])walk(order[i],true,j++);
   function fix(z,t){if(!fixed[z]){if(inside[z]!==t)throw Error("inconsistent symmetry");fixed[z]=1;changes++;count++}}
   for(let z=0;z<N;z++)if(!fixed[z]){const par=level[z]*m,u=par+Math.floor(z/n),v=offset+par+Math.floor(rot[z]/n);if(part[u]!==part[v]){const t=inside[z];for(const q of [z,neg[z]]){fix(q,t);fix(inverse[q],t);fix(reflect[q],t);fix(inverse[reflect[q]],t)}}}
  }while(iterate&&changes&&count<N);cached={index:cutIndex,fixed,rounds,count};}
  const near=new Uint8Array(N),ext=new Int32Array(m),ext2=new Int32Array(m),nearfull=new Int32Array(m),nearfull2=new Int32Array(m),pnear=new Int32Array(m),pnear2=new Int32Array(m);let E=0;
  for(let z=0;z<N;z++)if(fixed[z]&&inside[z]){near[z]=1;for(const y of right(z))near[y]=1;for(const y of right(inverse[z]))near[inverse[y]]=1;}
  for(let z=0;z<N;z++)if(near[z]){const i=Math.floor(z/n),j=Math.floor(rot[z]/n);nearfull[i]++;nearfull2[j]++;if(layers===2&&level[z]!==r%2){pnear[i]++;pnear2[j]++}if(fixed[z]&&!inside[z]){E++;ext[i]++;ext2[j]++;}}
  let upper=null,coarse=null;
 if(lower && n<=58){
  const available=[new Int32Array(m),new Int32Array(m)],outside=[new Int32Array(m),new Int32Array(m)],deeper=[new Int32Array(m),new Int32Array(m)];
  const poss=z=>!fixed[z]||inside[z];
  for(let z=0;z<N;z++){if(layers===2&&level[z]===r%2)continue;
   const i=Math.floor(z/n),j=Math.floor(rot[z]/n);
   if(!inside[z]){outside[0][i]++;outside[1][j]++;}
   if(fixed[z]&&inside[z])continue;
   if(right(z).some(poss)&&right(inverse[z]).some(k=>poss(inverse[k]))){available[0][i]++;available[1][j]++;}
   else if(fixed[z]){deeper[0][i]++;deeper[1][j]++;}
  }
  const budgets=outside.map((row,i)=>row.reduce((t,v,j)=>t+Math.min(v-deeper[i][j],available[i][j]),0));
  upper=Math.min(...budgets);coarse=outside[0].reduce((t,v)=>t+v,0);
 }
 return {ext,ext2,nearfull,nearfull2,pnear,pnear2,E,count,rounds,N,upper,coarse}
 };
}
const forcing=buildForced(n,cols,rot,ir,d,ranks);let seenRecord, info=[];
 const plans=[-1,...(n%2===0?[0,1]:[])].map(p=>['c','b','a'].map(k=>makePlan(n,cols,p,k)));
 function mixed(V,E,W,F,p){const P=plans[p];return Math.max(capacityCut(V,E,V,E,P[0]),capacityCut(W,F,W,F,P[1]),capacityCut(V,E,W,F,P[2]))}
 const Jp=cols.map(([a,c])=>ranks[mod(a+c)*n+c]),Jm=cols.map(([a,c])=>ranks[mod(a-c)*n+c]);const tail=new Int32Array(cols.length).fill(n),prefix=new Int32Array(cols.length),tail2=new Int32Array(cols.length).fill(n),prefix2=new Int32Array(cols.length);function cut(V,W,h,early){seenRecord=forcing(h,early);info.push([h,early,seenRecord.E,seenRecord.count,seenRecord.rounds,seenRecord.upper,seenRecord.coarse]);const ext=new Int32Array(cols.length),sec=new Int32Array(cols.length);for(let i=0;i<cols.length;i++){const k=V[i],right=k?Math.min(n,k+2):0,j=J[i],l=J[J[j]];sec[i]=Math.max(W[i],W[j],W[l],W[Jp[i]],W[Jm[i]],V[i],V[J[j]])-W[i];ext[i]=Math.max(right,V[j],V[l],V[Jp[i]],V[Jm[i]],W[i],W[J[j] ])-k}for(let i=0;i<cols.length;i++){ext[i]=Math.max(ext[i],seenRecord.ext[i],seenRecord.nearfull[i]-V[i]);sec[i]=Math.max(sec[i],seenRecord.ext2[i],seenRecord.nearfull2[i]-W[i]);}return mixed(V,ext,W,sec,0)}
 const A=[new Int32Array(cols.length),new Int32Array(cols.length)],B=[new Int32Array(cols.length),new Int32Array(cols.length)];const A2=[new Int32Array(cols.length),new Int32Array(cols.length)],B2=[new Int32Array(cols.length),new Int32Array(cols.length)];for(let h=0;h<=D;h++)for(let i=0;i<cols.length;i++){B[h%2][i]+=grid[h*cols.length+i];B2[h%2][i]+=second[h*cols.length+i]}function parity(U,W,p){const ext=new Int32Array(cols.length),sec=new Int32Array(cols.length);for(let i=0;i<cols.length;i++){const z=U[p][i],j=J[i],l=J[J[j]];sec[i]=Math.max(0,Math.max(W[p][j],W[p][l],W[p][Jp[i]],W[p][Jm[i]],U[p][i],U[p][J[j]])-W[1-p][i]);ext[i]=Math.max(0,Math.max(z?Math.min(n/2,z+1):0,U[p][j],U[p][l],U[p][Jp[i]],U[p][Jm[i]],W[p][i],W[p][J[j]])-U[1-p][i])}for(let i=0;i<cols.length;i++){ext[i]=Math.max(ext[i],seenRecord.ext[i],seenRecord.pnear[i]-U[1-p][i]);sec[i]=Math.max(sec[i],seenRecord.ext2[i],seenRecord.pnear2[i]-W[1-p][i]);}return mixed(U[1-p],ext,W[1-p],sec,2-p)}const asc=[],desc=[],pas=[],pds=[];for(let h=0;h<=D;h++){if(h>0){desc[h]=cut(tail,tail2,h,false);if(n%2===0)pds[h]=parity(B,B2,h%2)}for(let i=0;i<cols.length;i++){const v=grid[h*cols.length+i];tail[i]-=v;prefix[i]+=v;B[h%2][i]-=v;A[h%2][i]+=v;const w=second[h*cols.length+i];tail2[i]-=w;prefix2[i]+=w;A2[h%2][i]+=w;B2[h%2][i]-=w}if(h<D){asc[h]=cut(prefix,prefix2,h,true);if(n%2===0)pas[h]=parity(A,A2,h%2)}}
 const peak=hist.indexOf(Math.max(...hist));return{n,D,peak,info,spheres:[...hist],prefix_external:asc,tail_external:desc,prefix_parity:pas,tail_parity:pds};
}

function measure(old,rows){const keys=["prefix_external","prefix_parity","tail_external","tail_parity"],better=Object.fromEntries(keys.map(k=>[k,{strict:0,units:0}])),newComparisons=[];const counts={rising:0,falling:0};for(const q of rows){const o=old[q.n-3];for(const k of keys){const early=k.startsWith('prefix');for(let h=early?0:1;h<=(early?q.D-1:q.D);h++){const now=q[k][h]??0,prior=o[k][h]??0;if(now<prior||now>q.spheres[early?h+1:h-1])throw Error('unverified bound');if(now>prior){better[k].strict++;better[k].units+=now-prior;}}}for(let i=0;i<=q.D;i++){const k=i<q.peak?'prefix':i>q.peak?'tail':null;if(!k)continue;const m=r=>Math.max(r[k+'_external'][i]??0,r[k+'_parity'][i]??0);if(m(q)>=q.spheres[i]){counts[k==='prefix'?'rising':'falling']++;if(m(o)<q.spheres[i])newComparisons.push({n:q.n,radius:i,side:k,old:m(o),new:m(q),sphere:q.spheres[i]});}}}return {count:rows.length,counts,better,newComparisons}}

function summarize(rows, base, determinant) {
  const bounds = measure(base, rows);
  const previous = new Set(determinant.newComparisons.map(r => `${r.n}:${r.radius}:${r.side}`));
  const newComparisons = bounds.newComparisons.filter(r => !previous.has(`${r.n}:${r.radius}:${r.side}`));
  let sets = 0, reconstructed = 0, exactExterior = 0, maxRounds = 0;
  let upperTrials = 0, upperTighter = 0, upperExact = 0, upperDescending = 0;
  const distinctUpper = [];
  for (const row of rows) {
    const total = row.spheres.reduce((x,y)=>x+y,0);
    for (const [r, ball, exterior, forced, rounds, upper, coarse] of row.info) {
      ++sets;
      maxRounds = Math.max(rounds, maxRounds);
      if (forced === total) ++reconstructed;
      const actual = row.spheres[ball ? r+1 : r-1];
      assert.ok(exterior <= actual);
      if (exterior === actual) ++exactExterior;
      if (!ball || upper == null) continue;
      ++upperTrials;
      assert.ok(actual <= upper && upper <= coarse);
      if (upper < coarse) ++upperTighter;
      if (upper === actual) ++upperExact;
      if (r >= row.peak && upper <= row.spheres[r]) {
        ++upperDescending;
        if (coarse > row.spheres[r]) distinctUpper.push({n: row.n, radius:r,
          coarse, upper, current:row.spheres[r], next:actual});
      }
    }
  }
  return {levels:rows.length, counts:bounds.counts, newComparisons, sets, reconstructed,
    exactExterior, maxRounds, upperTrials, upperTighter, upperExact, upperDescending, distinctUpper};
}
const read = name => JSON.parse(fs.readFileSync(new URL(name, import.meta.url), "utf8"));
const base = read("two-column-profile-results.json").rows;
const upperLevel = Number(process.argv[2] ?? 99);
assert.ok(Number.isInteger(upperLevel) && upperLevel >= 3 && upperLevel <= 99);
const rows = base.filter(row=>row.n <= upperLevel).map(row=>{
  const result=cylinderWalk(row.n);
  assert.deepEqual(result.spheres,row.spheres);
  return result;
});
const report = summarize(rows,base,read("determinant-capacity-results.json"));
if (upperLevel===99) assert.deepEqual(report,read("forced-incidence-results.json"));
console.log(JSON.stringify(report,null,2));

