'use strict';
const {signedSpectrum}=require('./primitive-phase-row-traversal.cjs');
function verify(replay=false){const levels=[],equations=[];let population=0,terminal=0;
 for(let lo=1341;lo<=1349;lo+=2)for(const q of require('./complete-signed-spheres-'+lo+'-'+(lo+1)+'.json')){
  const n=q.n,m=n===1347?449:n,F=n===1347?[0,0,1,0]:[1348,1350].includes(n)?[0,1,-1,0]:[1,0,0,-1];
  if(n!==1341+levels.length||n%m||q.violation!==null)throw Error('coverage');
  let order=n**3,h=n;for(let p=2;p<=h;p++)if(h%p===0){order=order/(p*p)*(p*p-1);while(h%p===0)h/=p;}
  const peak=q.signed.indexOf(Math.max(...q.signed)),D=q.signed.length-1,total=a=>a.reduce((t,x)=>t+x,0);
  if(q.order!==order||total(q.signed)!==order||2*total(q.projective)!==order||q.terminal.length!==q.signed[D]||new Set(q.terminal.map(x=>x.join())).size!==q.terminal.length)throw Error('volume');
  if(q.signed.some((x,i)=>i&&(i<=peak?x<q.signed[i-1]:x>q.signed[i-1])))throw Error('original rank');
  for(const A of q.terminal){if((A[0]*A[3]-A[1]*A[2]-1)%n||A.reduce((v,x,i)=>v+x*F[i],0)%m)throw Error('terminal congruence');}
  if(replay&&JSON.stringify(signedSpectrum(n))!==JSON.stringify(q))throw Error('entire finite group replay');
  levels.push({n,order,peak,D,preceding:q.signed[D-1],terminal:q.signed[D]});equations.push({n,m,form:F});population+=order;terminal+=q.terminal.length;
 }if(population!==20136127104||terminal!==70||levels.length!==10)throw Error('totals');return {levels,equations,population,terminal};
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));module.exports={verify};
