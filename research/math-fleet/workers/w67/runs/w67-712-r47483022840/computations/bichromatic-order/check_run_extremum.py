'use strict';

// All quantities are integral. Scale (twice) the target inequality by two.
function verify(limit, maxWeight) {
  let walks = 0;
  function visit(length, left, right, score, leftCubes, rightCubes, rightCount) {
    const d = left - right;
    const defect = (left + right) ** 3 - 2 * score;
    if (2 * d ** 3 + rightCubes > 2 * defect ||
        -2 * d ** 3 + leftCubes > 2 * defect) {
      throw Error('signed budget failed');
    }
    if (right**3 > rightCount**2 * rightCubes || 4*rightCount**2*score + 2*rightCount**2*d**3 + right**3 > 2*rightCount**2*(left+right)**3) throw Error('count budget failed');
    walks++;
    if (length === limit) return;
    for (let w = 0; w <= maxWeight; w++) {
      const common = score + 6*w*left*right;
      visit(length + 1, left + w, right, common + 3*w*w*right, leftCubes+w**3,rightCubes,rightCount);
      visit(length + 1, left, right + w, common + 3*w*w*left, leftCubes,rightCubes+w**3,rightCount+1);
    }
  }
  visit(0,0,0,0,0,0,0);
  let sharp = 0;
  for (let t = 0; t <= 12; t++) {
    for (let d = 0; d <= 12; d++) {
      const score = 3*(2*t)**2*t + 6*(t+d)*t*(2*t) + 3*(t+d)**2*(2*t);
      if (4*score + 2*d**3 + (2*t)**3 !== 2*(4*t+d)**3) throw Error('equality failed');
      sharp++;
    }
  }
  let prescribedCountCases=0;
  for(let k=1;k<=12;k++)for(let t=0;t<=12;t++)for(let d=0;d<=12;d++){
    let a=t,b=0,score=0;
    function step(colour,w){score+=6*w*a*b+3*w*w*(colour?b:a);if(colour)a+=w;else b+=w;}
    for(let i=1;i<k;i++){step(false,2*t);step(true,2*t);}
    step(false,2*t);step(true,t+d);
    if (a-b!==d || b!==2*k*t || 4*k*k*score+2*k*k*d**3+b**3!==2*k*k*(a+b)**3) throw Error('sharpness for k runs');
    prescribedCountCases++;
  }
  return {walks, equalityCases:sharp,prescribedCountCases};
}
console.log(JSON.stringify(verify(6,3)));
