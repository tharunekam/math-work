import {field7} from './nineteen-line-projections.mjs';
function shortCerts(regimes){
 const F=field7(),V=Array.from({length:49},(_,i)=>i),H=[1,3].map(g=>V.filter(u=>F.norm(u)===g)),C=Array.from({length:6},(_,i)=>V.find(u=>F.norm(u)===i+1));
 const conf=H.map(axes=>[0,1,2,3].map(k=>C.map(x=>axes.filter(u=>F.dot(u,x)===k).length)));
 const seen=new Set(),tests=[];const waves=Array.from({length:3**7},(_,code)=>Array.from({length:7},(_,i)=>Math.floor(code/3**i)%3-1));waves.push(...[[2,1,0,-2,-2,0,1],[2,0,-2,1,1,-2,0],[2,-2,1,0,0,1,-2],[3,2,-1,-3,-3,-1,2],[3,-1,-3,2,2,-3,-1],[3,-3,2,-1,-1,2,-3],[4,2,-1,-4,-4,-1,2],[4,-1,-4,2,2,-4,-1],[4,-4,2,-1,-1,2,-4],[5,3,-1,-5,-5,-1,3],[5,-1,-5,3,3,-5,-1],[5,-5,3,-1,-1,3,-5],[6,4,-1,-5,-5,-1,4],[6,-1,-5,4,4,-5,-1],[6,-5,4,-1,-1,4,-5],[7,4,-2,-6,-6,-2,4],[7,-2,-6,4,4,-6,-2],[7,-6,4,-2,-2,4,-6],[8,5,-2,-7,-7,-2,5],[8,-2,-7,5,5,-7,-2],[8,-7,5,-2,-2,5,-7],[9,6,-2,-8,-8,-2,6],[9,-2,-8,6,6,-8,-2],[9,-8,6,-2,-2,6,-8],[10,6,-2,-9,-9,-2,6],[10,-2,-9,6,6,-9,-2],[10,-9,6,-2,-2,6,-9],[11,7,-2,-10,-10,-2,7],[11,-2,-10,7,7,-10,-2],[11,-10,7,-2,-2,7,-10],[12,7,-3,-11,-11,-3,7],[12,-3,-11,7,7,-11,-3],[12,-11,7,-3,-3,7,-11],[13,8,-3,-12,-12,-3,8],[13,-3,-12,8,8,-12,-3],[13,-12,8,-3,-3,8,-12],[14,9,-3,-13,-13,-3,9],[14,-3,-13,9,9,-13,-3],[14,-13,9,-3,-3,9,-13],[15,9,-3,-14,-14,-3,9],[15,-3,-14,9,9,-14,-3],[15,-14,9,-3,-3,9,-14]]);for(const w of waves){const rep=[0,1,2,3].map(k=>w.reduce((s,x,i)=>s+x*w[(i+k)%7],0)),key=rep.join();if(seen.has(key))continue;seen.add(key);for(let j=0;j<2;j++){const co=C.map((c,i)=>rep.reduce((sum,v,k)=>sum+(k?2:1)*v*conf[j][k][i],0));const constant=84*rep[0]-252*w.reduce((a,b)=>a+b)**2;tests.push({w,g:[1,3][j],weight:co,constant,complexity:w.reduce((a,b)=>a+Math.abs(b),0)});}}
 const A=[];for(const {b} of regimes)for(let d=1;d<=6;d++){const quota=C.map((_,i)=>22*b[i+1]-(i+1===d?21:0)),N=210-quota.reduce((a,b)=>a+b,0);
 const forms=tests.map(f=>{let z=f.constant+f.weight.reduce((s,c,i)=>s+c*quota[i],0);return f.weight.map(c=>z+N*c);});let best=null;
 for(let i=0;i<forms.length;i++)if(Math.max(...forms[i])<0&&(!best||best.C>tests[i].complexity)){best={i,j:-1,a:1,b:0,C:tests[i].complexity};}
 if(!best)for(let i=0;i<forms.length;i++)for(let j=0;j<i;j++){
 if(forms[i].some((v,k)=>v>=0&&forms[j][k]>=0))continue;for(let a=1;a<=16;a++)for(let b=1;b<=16;b++)if(forms[i].every((v,k)=>a*v+b*forms[j][k]<0)){const C=tests[i].complexity+tests[j].complexity;if(!best||best.C>C)best={i,j,a,b,C};}
 }
 if(!best){A.push({b,d,none:true});continue;}const {i,j,a,b:scale}=best,weights=tests[i].weight.map((v,k)=>a*v+(j<0?0:scale*tests[j].weight[k])),constant=a*tests[i].constant+(j<0?0:scale*tests[j].constant);
 A.push({b,d,tests:[[a,tests[i]],...(j>=0?[[scale,tests[j]]]:[])],weights,constant,margin:Math.max(...weights)*N+constant+weights.reduce((s,c,k)=>s+c*quota[k],0)});}
 return A;}

// Enumerate ten labels distributed over six nonempty banks with at most three singleton banks.
const regimes=[],seen=new Set();
for(let a=1;a<=3;a++)for(let b=1;b<=3;b++)for(let c=1;c<=3;c++)for(let d=1;d<=3;d++)for(let e=1;e<=3;e++)for(let f=1;f<=3;f++){
 const B=[0,a,b,c,d,e,f];if(a+b+c+d+e+f!==10||B.filter(x=>x===1).length>3)continue;
 const k=[1,2,3,4,5,6].map(g=>[0,...[1,2,3,4,5,6].map(h=>B[h*g%7])].join(',')).sort()[0];
 if(!seen.has(k)){seen.add(k);regimes.push({b:k.split(',').map(Number)});}
}
const res=shortCerts(regimes);
if(res.length!==78||res.some(r=>r.none||r.margin>=0))throw Error('positive compatible histogram');
console.log(JSON.stringify(res,null,2));
