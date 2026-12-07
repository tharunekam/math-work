'use strict';
const {fixedProfile}=require('./compact-terminal-profile.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {primitiveRows,shortPowerLift,smallK,checkWord}=require('./verify-principal-and-cusp-through-50.cjs');
const {mixedParts}=require('./verify-mixed-terminal-68.cjs');
function rotatedCuspCandidates(radius,minN){
 const {rows,maxima}=primitiveRows(radius),H=maxima[radius],byLevel=new Map();let matrices=0;
 for(const [c,d] of rows){if(c<minN-1)continue;
  for(const offset of [-1,1]){const total=c+offset;
   for(let z=1;z*minN<=total;z++){if(total%z)continue;const n=total/z,t=(d%n+n)%n,k=Math.min(t,n-t);
    if(k<24||200*k>93*n)continue;
    for(const a0 of [d,-d,d+1,d-1,-d+1,-d-1]){
     for(let a=a0+n*Math.ceil((-H-a0)/n);a<=H;a+=n){if((a*d-1)%c)continue;
      matrices++;let v=byLevel.get(n);if(!v){v=new Set();byLevel.set(n,v);}v.add(k);
     }
    }
   }
  }
 }return {radius,minN,H,rowCount:rows.length,matrices,byLevel:[...byLevel].sort((a,b)=>a[0]-b[0]).map(([n,v])=>[n,[...v].sort((a,b)=>a-b)])};
}
function splitTransfer(shape,j,cap){
 const can=v=>v.find(x=>x)<0?v.map(t=>-t):v,mul=([a,b,c,d],[e,f,g,h])=>can([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]),I=[1,0,0,1],S=[0,-1,1,0],T=[1,1,0,1],V=[1,-1,0,1],letters=[S,T,V];
 const balls=[[I]],seen=new Set([I.join()]);for(let d=1;d<=3;d++){let nxt=[];for(let x of balls[d-1])for(let h of letters){let y=mul(x,h),k=y.join();if(!seen.has(k)){seen.add(k);nxt.push(y);}}balls.push(nxt);}
 const ring=(x,r)=>balls[r].map(y=>mul(x,y).join()),nbr=x=>[x.join(),...ring(x,1)];
 const universe=[...new Map(shape.flatMap(x=>[I,S,T,V].map(h=>{let y=mul(x,h);return [y.join(),y];}))).values()],U=universe.map(x=>x.join()),stars=universe.map(nbr),two=universe.map(x=>[...nbr(x),...ring(x,2)]),three=universe.map(x=>ring(x,3));
 const stats={closed:U.length,j,cap,markings:0,affordable:0,exposed:0,min:null,examples:[]};
 for(let ui=0;ui<U.length;ui++)for(let delta of [1,2])for(let e of [-1,1]){
  const u=universe[ui],rot=mul(u,S).join(),ray=i=>mul(u,[1,e*i,0,1]).join(),Y=ray(delta-1),excluded=new Set([U[ui],rot]);
  for(let i=0;i<=5;i++){const y=mul(u,[1,-e*i,0,1]);let z=i<=3?Math.min(3,delta+i-1):delta+i>=2?1:0;
   for(let r=0;r<=z;r++)for(let key of ring(y,r))excluded.add(key);}
  const allowed=U.map((x,i)=>excluded.has(x)?-1:i).filter(i=>i>=0);
  function visit(ix,A){if(A.length<j){for(let k=ix;k<=allowed.length-j+A.length;k++)visit(k+1,[...A,allowed[k]]);return;}
   stats.markings++;const N=new Set(A.flatMap(i=>stars[i])),NR=new Set([...N,...stars[ui]]),score=N.size+NR.size+Number(!N.has(rot))+Number(!N.has(Y));
   stats.min=stats.min===null?score:Math.min(stats.min,score);if(score>cap)return;stats.affordable++;
   const shadow=new Set(A.flatMap(i=>two[i]));if(A.every(i=>three[i].some(w=>!shadow.has(w)))){stats.exposed++;if(stats.examples.length<4)stats.examples.push({ui,A,delta,e,score});}
  }visit(0,[]);
 }return stats;
}

function verify(){
 const crossings=rotatedCuspCandidates(27,1341),repairs=[];
 for(const [n,ks] of crossings.byLevel)for(const k of ks){
  const t=smallK(n,k);
  if(t.diameterTooLarge){repairs.push([n,k,{upper:t.upper,group:t.group}]);continue;}
  const w=shortPowerLift(n,k,k);if(!w)throw Error('possible short rotated cusp');checkWord(n,k,w);
  repairs.push([n,k,w]);
 }
 if(crossings.rowCount!==635622||crossings.matrices!==1420||repairs.length!==332)throw Error('rotated cusp enumeration');
 const p=fixedProfile(3,34,2).profile,f=Object.fromEntries(p.map((x,q)=>[q,q%2?2*Math.ceil(x[0]/4):x[0]/2]));
 const parts=mixedParts(70,p,f);
 const expect=[[5,[24],6],[6,[22],6],[8,[6,6,6],2],[8,[9,9],2],[8,[18],6],[9,[8,8],2],[9,[16],6],[11,[6,6],2],[13,[8],6],[14,[6],6],[16,[1,1],2],[16,[2],6],[17,[],10]];
 if(parts[1].unpaid.length||JSON.stringify(parts[0].unpaid.map(z=>[z.j,z.parts,z.gap]))!==JSON.stringify(expect))throw Error('partition');
 const transfers=[];
 for(const [q,n,j,cap]of [[6,12,8,33],[9,18,8,33],[8,16,9,37],[6,12,11,45]]){
  const A=enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned;
  const records=A.map(x=>splitTransfer(x,j,cap));if(records.some(r=>r.exposed)||A.length!==(q===6?1:2))throw Error('marked transfer');
  transfers.push({q,n,j,cap,records});
 }return {crossings,repairs,parts,transfers};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify,rotatedCuspCandidates,splitTransfer};
