import fs from 'node:fs';
import {createHash} from 'node:crypto';
function canonicalSix(w){
 const n=6,V=[0,1,2,3,4,5],H=[0,1,2,3,4],mat=V.map(()=>Array(6).fill(-1)),deg=V.map(()=>Array(5).fill(0));
 let z=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const c=w[z++];mat[i][j]=mat[j][i]=c;deg[i][c]++;deg[j][c]++;}
 const cmp=(a,b)=>a-b;const col=H.map(h=>deg.map(r=>r[h]).sort(cmp).reduce((s,d)=>s*6+d,0));
 const vr=V.map(i=>H.map(h=>col[h]*6+deg[i][h]).sort(cmp).join(","));let sorted=V.map(i=>[vr[i],i]).sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);
 let best=Infinity;
 function emit(p,mask){if(p.length===n){const c=[-1,-1,-1,-1,-1];let nc=0,res=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const h=mat[p[i]][p[j]];if(c[h]===-1)c[h]=nc++;res=6*res+c[h];}if(res<best)best=res;return;}
 const domain=sorted[p.length][0];for(const i of V)if(!(mask&(1<<i))&&vr[i]===domain){p.push(i);emit(p,mask|(1<<i));p.pop();}}emit([],0);return best;
}
function signedSixCensus(five,six,canon){
 const permutations=ar=>ar.length?ar.flatMap((x,i)=>permutations(ar.filter((_,j)=>i!==j)).map(z=>[x,...z])):[[]];
 const norm=w=>{const c=[-1,-1,-1,-1,-1];let next=0,s=0;for(const z of w){if(c[z]===-1)c[z]=next++;s=6*s+c[z];}return [s,next];};
 const ix=(n,a,b)=>{const i=Math.min(a,b),j=Math.max(a,b);return i*(2*n-i-1)/2+j-i-1;};
 const pi=permutations([0,1,2,3,4]).map(v=>{const s=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)s.push(ix(5,v[i],v[j]));return s;});
 const okay5=new Set;for(const w of five.filter(w=>Math.max(...w)<5))for(const p of pi)okay5.add(norm(p.map(i=>w[i]))[0]);const K=new Set(six.map(([id,w])=>canon(w))),negative=Array.from({length:7},()=>new Set),positive=new Set;
 const cuts=[];for(let skip=0;skip<6;skip++){const s=[];for(let i=0;i<6;i++)if(i!==skip)for(let j=i+1;j<6;j++)if(j!==skip)s.push(ix(6,i,j));cuts.push(s);}
 let test=0,pass=0,fail=0;
 for(const w of five.filter(w=>Math.max(...w)<4)){for(let spoke=0;spoke<3125;spoke++){let q=0;const ext=[];for(let i=0;i<5;i++){for(let j=i+1;j<5;j++)ext.push(w[q++]);ext.push(Math.floor(spoke/5**(4-i))%5);}let low=0,ok=true;
 for(const s of cuts){const [z,n]=norm(s.map(i=>ext[i]));if(!okay5.has(z)){ok=false;break;}if(n<=4)low++;}if(!ok)continue;test++;const code=canon(ext);if(K.has(code)){pass++;positive.add(code);}else if(new Set(ext).size===5){fail++;negative[low].add(code);}}}
 return {allFiveDeletionCandidates:test,trueSixPresentations:pass,requiredSignedPresentations:fail,distinctPositive:positive.size,distinctSignedByLowFiveCount:negative.map(s=>s.size)};
}
const [a,b]=process.argv.slice(2);function read(p,h){const t=fs.readFileSync(p);if(createHash('sha256').update(t).digest('hex')!==h)throw Error("bad input "+p);return JSON.parse(t);}const L=read(a,"05b8d5e7967c2a694f893eee6e7624f53e55671b5deb1e0abd679cca60811ab7"),B=read(b,"9d1befed2dd6c8eb527866ff2883861416d30991597feaab7887b9bcaaaf8087");console.log(JSON.stringify(signedSixCensus(L.patterns,B.models[6],canonicalSix),null,2));
