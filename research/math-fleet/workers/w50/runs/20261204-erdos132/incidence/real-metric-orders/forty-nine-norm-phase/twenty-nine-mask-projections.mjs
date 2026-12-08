import {fourProjection} from './nineteen-line-projections.mjs';
function spectraN(n){const S=fourProjection(n),out={};for(const U of [[1,2,3],[1,2,4],[1,3,4],[2,3,4]]){ const rows=[];out[U.join('')]=rows;
 for(let d=1;d<=6;d++){const E=[0,...[1,2,3,4,5,6].map(h=>(n+1)*(U.includes(h)?1:2)-(h===d?15:0))];
 const extra=n*(n-1)/2-E.reduce((a,b)=>a+b,0);
 const go=(i,k)=>{if(i===6){E[i]+=k;let u=S.check(E);if(u.ok)rows.push({E:E.slice(),d,queries:u.queries});E[i]-=k;return;}for(let a=0;a<=k;a++){E[i]+=a;go(i+1,k-a);E[i]-=a;}};
 go(1,extra);}}
 return out;}

const r=spectraN(20);if(Object.values(r).map(x=>x.length).join()!=='0,0,514,62')throw Error('twenty-site quota census');
console.log(JSON.stringify(r,null,2));
