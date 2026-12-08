import {fourProjection} from './nineteen-line-projections.mjs';
export function census(n,k,capNine){
 const F=field7(),S=fourProjection(n),seen=new Set(),all=[];
 const B=[0],hvec=[];
 function visit(){if(B.length===7){if(B.reduce((a,b)=>a+b)!==k||B.filter(x=>x===1).length>=4)return;let keys=[];
 for(let g=1;g<7;g++){const row=[0,...Array.from({length:6},(_,j)=>B[(j+1)*g%7])];keys.push(row.join());}
 const key=keys.sort()[0];if(!seen.has(key)){seen.add(key);hvec.push(key.split(',').map(Number));}return;}for(let j=1;j<=3;j++){B.push(j);visit();B.pop();}}
 visit();for(const b of hvec){let unique=0,cases=[],perD=[];
 for(let d=1;d<=6;d++){const minR=k===10?Math.max(1,n-capNine):n-14, E=[0,...Array.from({length:6},(_,j)=>(n+1)*b[j+1]-(j+1===d?n+1-minR:0))],slack=n*(n-1)/2-E.reduce((s,x)=>s+x),prior=cases.length;
 const go=(i,q)=>{if(i===6){E[6]+=q;unique++;const t=S.check(E);if(t.ok)cases.push({E:E.slice(),d,queries:t.queries});E[6]-=q;return;}for(let a=0;a<=q;a++){E[i]+=a;go(i+1,q-a);E[i]-=a;}};if(slack>=0)go(1,slack);perD.push(cases.length-prior);}
 all.push({b,examined:unique,perD,cases});}
 return all;
}
