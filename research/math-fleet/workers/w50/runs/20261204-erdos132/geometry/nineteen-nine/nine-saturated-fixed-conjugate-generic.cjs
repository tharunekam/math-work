'use strict';
const {pp}=require('../../certificates/nine-core-nine/fields/moving-124-polynomials.js');
const word='011023323214456120203330206544415614';
const profiles=['000333707','002027270','020200727','033007073','270072002','370070330'];
function checkSign(sign) {
  if(sign!==1&&sign!==-1)throw Error('orientation sign required');
  const s=BigInt(sign);
  const points=[[[4n],[]],[[0n,2n],[6n*s]],[[-2n],[6n]],[[-2n],[-6n]],[[0n,2n],[-6n*s]],[[-3n*s,-1n],[-3n*s,3n]],[[3n*s,-1n],[-3n*s,-3n]],[[3n*s,-1n],[3n*s,3n]],[[-3n*s,-1n],[3n*s,-3n]]];
  const norm=p=>pp.add(pp.scale(pp.mul(p[0],p[0]),3),pp.mul(p[1],p[1]));
  const dist=(a,b)=>norm(a.map((x,i)=>pp.sub(x,b[i])));
  const palette=Array(7);let k=0;
  for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){
    const color=Number(word[k++]),d=dist(points[i],points[j]);
    if(palette[color]&&pp.sub(d,palette[color]).length)throw Error('core identity failed');
    palette[color]=d;
  }
  function divide(p,c){const d=BigInt(c);if(p.some(x=>x%d))throw Error('inexact polynomial division');return p.map(x=>x/d);}
  const records=[],valid=[];
  for(const profile of profiles){
    const d0=palette[Number(profile[0])],d2=palette[Number(profile[2])],d3=palette[Number(profile[3])];
    const point=[divide(pp.sub(pp.add(d2,d3),pp.scale(d0,2)),72),divide(pp.sub(d3,d2),24)];
    const fresh=[],residuals=[];
    for(let i=0;i<9;i++){
      const value=dist(point,points[i]),color=Number(profile[i]);
      if(color===7)fresh.push(value);
      else {const residual=pp.sub(value,palette[color]);if(residual.length)residuals.push({site:i,polynomial:residual});}
    }
    let obstruction=null;
    if(residuals.length){
      const a=residuals.find(r=>r.polynomial.join(',')==='-48,48');
      const b=residuals.find(r=>r.polynomial.join(',')==='0,96');
      if(!a||!b)throw Error('missing constant-combination obstruction');
      const constant=pp.sub(pp.scale(a.polynomial,2),b.polynomial);
      if(constant.length!==1||constant[0]!==-96n)throw Error('invalid residual obstruction');
      obstruction={sites:[a.site,b.site],coefficients:[2,-1],constant:'-96'};
    } else {
      if(fresh.length!==2||fresh.some(p=>pp.sub(p,[48n,-48n,48n]).length))throw Error('fresh length identity failed');
      valid.push({profile,point});
    }
    records.push({profile,point:point.map(p=>p.map(String)),fresh:fresh.map(p=>p.map(String)),residuals:residuals.map(r=>({site:r.site,polynomial:r.polynomial.map(String)})),obstruction});
  }
  if(valid.length!==3)throw Error('three generic observers expected');
  const oldColor=sign===1?5:6;
  for(let i=0;i<valid.length;i++)for(let j=0;j<i;j++)if(pp.sub(dist(valid[i].point,valid[j].point),palette[oldColor]).length)throw Error('observer mutual-distance identity failed');
  return {sign,metric:[3,1],parameter:'t=2x',coordinateScale:4,squaredLengthScale:48,points:points.map(p=>p.map(q=>q.map(String))),palette:palette.map(p=>p.map(String)),distanceIdentities:36,profileChecks:54,records,validProfiles:valid.map(r=>r.profile),maximumGenericOutsiders:3,mutualOldColor:oldColor};
}
function verify(){return {word,profiles,orientations:[checkSign(1),checkSign(-1)],maximumGenericOutsiders:3};}
module.exports={word,profiles,checkSign,verify};
if(require.main===module)console.log(JSON.stringify(verify()));
