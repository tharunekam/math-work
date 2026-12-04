'use strict';
function assess(data){
 const perms=[];function perm(xs,ys){if(!ys.length){perms.push(xs);return}for(let i=0;i<ys.length;i++)perm([...xs,ys[i]],ys.filter((_,j)=>j!==i))}perm([],[0,1,2,3,4,5]);
 const mod=(a,b)=>((a%b)+b)%b;
 function spin(U,m){return Array.from({length:6},(_,i)=>{let j=i<2?i:i<4?2+mod(i-2-m,2):4+mod(i-4-m,2),k=U[j];return k<3?k:3+mod(k-3+m,3)})}
 function ok(L,U){let i=0;const seen=new Set();while(!seen.has(i)){seen.add(i);i=U[L[i]]}return i===0&&seen.size===6}
 const rows=perms.map(U=>{let missed=[],wit=[];for(const r of data.results)for(let m=2;m<8;m++){let u=spin(U,m),id=r.records.findIndex(x=>ok(x.wiring,u));if(id<0)missed.push([r.t,m]);else wit.push([r.t,m,id])}return {U,missed,covered:wit.length,witnesses:wit}});
 const hist={};for(const r of rows)hist[r.covered]=(hist[r.covered]||0)+1;rows.sort((a,b)=>b.covered-a.covered||a.U.join().localeCompare(b.U.join()));
 return {orientation:data.orientation,coverageHistogram:hist,universal:rows.filter(r=>r.covered===48),best:rows.filter(r=>r.covered===rows[0].covered),rows:rows.map(({U,covered,missed})=>({U,covered,missed}))}
}
if(require.main===module){let fs=require('fs');console.log(JSON.stringify(process.argv.slice(2).map(p=>assess(JSON.parse(fs.readFileSync(p,'utf8')))),null,2))}
