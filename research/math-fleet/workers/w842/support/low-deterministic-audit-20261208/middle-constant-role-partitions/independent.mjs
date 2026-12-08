import {readFileSync,writeFileSync} from 'node:fs';
function audit(rows){
 const partitions=[];function rec(p){if(p.length===5){partitions.push(p);return;}for(let v=0;v<=Math.max(...p)+1;v++)rec([...p,v]);}rec([0]);
 const groups=Array.from({length:6},(_,t)=>partitions.filter(p=>Math.max(...p)+1===t).map(p=>({p,n:Array.from({length:3},(_,x)=>Array.from({length:3},(_,y)=>new Set([p[0],...(x>0?[p[1]]:[]),...(y>0?[p[2]]:[]),...(x===2?[p[3]]:[]),...(y===2?[p[4]]:[])]).size))})));
 function div(n){const d=[];for(let x=1;x*x<=n;x++)if(n%x===0){d.push(x);if(x*x!==n)d.push(n/x);}return d.sort((a,b)=>a-b);}
 function has(a,b,p,m,ds){for(let x=0;x<3;x++)for(let y=0;y<3;y++){const z=m-p.n[x][y];if(x===0||y===0){if(z===0)return true;continue;}if(z<=0)continue;const ax=x===1?1:2,bx=x===1?1:a,ay=y===1?1:2,by=y===1?1:b;for(const d of ds[z])if(d>=ax&&d<=bx&&z/d>=ay&&z/d<=by)return true;}return false;}
 let tests=0,w=[],residual=[],hist={};for(const [m,c] of rows){const ds={};for(let t=1;t<=5;t++)ds[m-t]=div(m-t);let found=null;outer:for(let t=1;t<=5;t++){const P=c-t;for(const a of div(P)){const b=P/a;if(a<2||b<2||a>b)continue;for(const p of groups[t]){tests++;if(!has(a,b,p,m,ds)){found=[m,c,a,b,t,...p.p];break outer;}}}}if(found){w.push(found);hist[found[4]]=(hist[found[4]]||0)+1;}else residual.push([m,c]);}
 return {partitions:partitions.length,checked:rows.length,tests,w,residual,hist};
}
const rows=readFileSync(new URL('./input.csv',import.meta.url),'utf8').trim().split('\n').slice(1).map(s=>s.split(',').map(Number));
const out=audit(rows);
for(const [name,h,r] of [['witnesses.csv','m,c,a,b,t,tail,at,bt,aa,bb',out.w],['residuals.csv','m,c',out.residual]]){const expected=readFileSync(new URL(name,import.meta.url),'utf8');if(h+'\n'+r.map(x=>x.join(',')).join('\n')+'\n'!==expected)throw Error(name+' mismatch');}
console.log(JSON.stringify({partitions:out.partitions,checked:out.checked,tests:out.tests,certified:out.w.length,residuals:out.residual.length,hist:out.hist}));
