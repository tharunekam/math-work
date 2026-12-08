'use strict';
function gcd(a,b){return b?gcd(b,a%b):a}
function pol(r,n,S){
  // In the variable q=1-p. Multiplying by r+2 clears the residue denominator.
  return (r+2n)*r*(r*r-1n)*n*n+((r+2n)*(-r*r+3n*r+3n)-4n*r)*n*S-3n*(r+2n)*S*S;
}
function run(){
  const scale=10n**30n,cases=[];
  for(let j=0;j<99;j++){
    const r=8n+6n*BigInt(j),lo0=scale/r,hi0=(scale*(r*r+2n)+r**3n-1n)/(r**3n);
    let lo=lo0,hi=hi0;
    if(pol(r,lo,scale)>=0n||pol(r,hi,scale)<=0n)throw Error('root outside proved window');
    while(hi-lo>1n){const m=(hi+lo)/2n;if(pol(r,m,scale)<=0n)lo=m;else hi=m}
    const den=r*(r+3n)*(r*r+4n*r+6n);
    const num=(r+3n)*(r*r+4n*r+6n)+2n*(r-5n);
    if(pol(r,num,den)>=0n||num*scale>=lo*den)throw Error('published comparison');
    const c=5n*r**3n+20n*r*r+21n*r-6n;if(c<=0n)throw Error('comparison identity');
    if((r-2n)*(r+3n)*(r*r+4n*r+6n)-(r*r+3n*r+3n)*(r-5n)*(r+2n)!==c)throw Error('symbolic comparison');
    const out={rank:Number(r),p_lower_bracket:String(scale-hi),p_upper_bracket:String(scale-lo)};
    if(j===0){out.published_num='327';out.published_den='374';if(num*374n!==47n*den)throw Error('published rank8')}
    cases.push(out);
  }
  if(1613n*1613n-4n*840n*768n!==21289n)throw Error('rank-eight discriminant');
  return {scale:String(scale),ranks:cases,rankEightDiscriminant:'21289'};
}
module.exports={run,pol};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
