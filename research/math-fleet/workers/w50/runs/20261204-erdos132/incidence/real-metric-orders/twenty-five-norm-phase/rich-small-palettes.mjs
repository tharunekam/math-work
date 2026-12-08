import {pathToFileURL} from 'node:url';
import {enumerateDoubles} from './eight-double-second-differences.mjs';
import {cyclicScreen} from './shared-cyclic-order.mjs';
// Test doubled digit supports against compatible first and mixed physical differences.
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


export function examineAll(groups,s,kTotal,richCounts,menusOnly=false){
 const results=[];
 for(const group of groups){const t=group.t,c=s-t,u=s-2*t;
  const stats={t,c,assignments:0,budgets:0,menus:0,eligible:0,sets:0,passing:0},examples=[];
  for(const {T,A} of group.samples){stats.assignments++;
  const pairs=[];for(let i=0;i<t;i++)for(let j=0;j<i;j++){
    const d=sub(T[j],T[i]);pairs.push([norms[T[i]][T[j]],dot(d,A[i]),dot(d,A[j])]);
  }
  for(let a=1;a<=3;a++)for(let l=1;l<=3;l++)for(let m=1;m<=3;m++){
    const n=kTotal-a-l-m;if(n<1||n>3)continue;const B=[0,a,l,m,n];if(c>=16&&B.slice(1).includes(1))continue;
    if(pairs.some(([h,p,q])=>B[h]===1 || (B[h]===2&&(p||q)) || (B[h]===3&&p&&q&&p!==q&&p!==mod(-q))))continue;
    stats.budgets++;
    const steps=B.map((v,h)=>v===2?(pairs.some(e=>e[0]===h)?[0]:[1,2]):[0]);
    for(const p1 of steps[1])for(const p2 of steps[2])for(const p3 of steps[3])for(const p4 of steps[4]){
      const P=[0,p1,p2,p3,p4];stats.menus++;const eligible=V.filter(x=>!T.includes(x)&&T.every((y,i)=>{
       const h=norms[y][x],p=dot(sub(x,y),A[i]);return B[h]===3||!p||(B[h]===2&&(p===P[h]||p===mod(-P[h])));}));
      if(eligible.length<u)continue;stats.eligible++;
      if(menusOnly){examples.push({T,A,B,P,eligible});continue;}
      function rec(start,S){if(S.length===u){
       stats.sets++;const C=[...T,...S];
       for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){const h=norms[C[i]][C[j]];if(B[h]===1)
         for(let k=0;k<j;k++)if(norms[C[i]][C[k]]===h&&norms[C[j]][C[k]]===h)return;}
       if(richCounts){const counts=[0,0,0,0,0];for(let i=0;i<C.length;i++)for(let j=0;j<i;j++)counts[norms[C[i]][C[j]]]+=(i<t?2:1)*(j<t?2:1);
        if(B.some((b,h)=>counts[h]<b*(s+1)))return;}
       stats.passing++;examples.push({T,A,B,P,S:[...S]});return;}
       for(let i=start;i<=eligible.length-(u-S.length);i++){S.push(eligible[i]);rec(i+1,S);S.pop();}
      }rec(0,[]);
    }
  }}
  results.push({stats,examples});
 }return results;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
const all=cyclicScreen([3,4,5].map(t=>enumerateDoubles(0,t)));
const eight=examineAll(all,18,8,false), nine=examineAll(all.filter(g=>g.t>=4),20,9,false);
if(eight.some(r=>r.stats.passing!==0)||nine.reduce((n,r)=>n+r.stats.passing,0)!==4)throw Error('unexpected survivors');
console.log(JSON.stringify({initial:all.map(r=>({t:r.t,input:r.input,configs:r.configs})),eight,nine},null,2));
}
