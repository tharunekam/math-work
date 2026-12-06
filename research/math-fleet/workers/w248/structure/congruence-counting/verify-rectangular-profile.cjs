'use strict';

const profile=i=>i<3?[0,4,6][i]:[8,10,11,12][(i-3)%4]+6*Math.floor((i-3)/4);
const general=[9,9,6,7,6,7,9,0,5,6,0,0,9,3,0,0];
const exposed=[27,27,20,27,16,26,27,13,20,27,0,18,16,16,27,12,3,24,0,0,27,4,0,0,16,27,0,0,4,16,0,0];

function certify(weights,scale,n,d,num,den) {
  if(weights.some(x=>!Number.isInteger(x)||x<0||x>scale))throw Error('invalid allocation');
  const sum=[0];
  for(const v of weights)sum.push(sum.at(-1)+v);
  const pref=i=>sum[Math.min(i,weights.length)];
  const tight=[];
  for(let k=1;k<=weights.length;k++){
    const cost=n*pref(k)+d*(scale*profile(k)-pref(profile(k)));
    const surplus=den*cost-num*d*scale*k;
    if(surplus<0)throw Error('invalid prefix at '+k);
    if(!surplus)tight.push(k);
  }
  return {width:weights.length,numerator:num,denominator:den,tight};
}
function witness(u,n,d) {
  let scaled=0;
  for(let i=1,k=1;i<=profile(u.length);i++){
    while(profile(k)<i)k++;
    scaled+=Math.max(n*(u[i-1]||0),d*u[k-1]);
  }
  const mass=u.reduce((a,b)=>a+b,0);
  if(scaled>=2*d*mass)throw Error('expected strict failure of the linear profile relaxation');
  return {width:u.length,mass,scaledCost:scaled,scale:d};
}
function verify() {
  const repr=(v,k)=>Array(k).fill(v);
  return {bounds:[certify(general,9,3,2,181,90),certify(exposed,27,7,4,1733,864)],
    nextWidth:[witness([27,...repr(18,3),...repr(12,6),...repr(8,7)],3,2),
      witness([16807,...repr(9604,3),...repr(5488,6),...repr(3136,8),...repr(1792,12),...repr(1024,3)],7,4)]};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify};
